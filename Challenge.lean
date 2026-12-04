module

public import Mathlib

/-!
# A matching threshold for the rotated surface code: Theorem 1.1

The statement of Theorem 1.1 of T. S. Tomar, *A matching threshold of 2×10⁻³ for the rotated surface code under
circuit-level noise*, version 4 (doi:10.5281/zenodo.23725694). For the memory experiment of §1 with odd distance
`d ≥ 3`, `T ≥ 1` rounds and basis `B`, under the circuit-level noise of §1.2 at rate `0 < p ≤ 13/12500 = 1.04·10⁻³`,
decoded with weights `log((1 - r_e)/r_e)` for admissible `r` (`q_e (1 - q_e) ≤ r_e ≤ q_e` on every edge), the
probability `PfailExp d T B p r` that some minimum-weight correction predicts the logical flip wrongly is at most
`((T+1)(d+1)/2) · aOf (154/15 · p) · λ^(d-1)/(1-λ)` and at most `0.104 (T+1)(d+1) λ^d/(1-λ)`, where `λ = 31√p` and
`aOf q = 2√(q/(1-q))`.

The definitions that the statement uses are copied from the modules named before each block, verbatim apart from the
options below, in an order compatible with their imports, and the statement, with its docstring adapted for this file,
from `QEC/Checks/Thm11V3.lean`. Lean reuses an identical auxiliary match function made earlier
in the same file. Here the definitions of several modules share one file, so `set_option bootstrap.genMatcherCode false`
(on `endF` and `logPts`, and on the inner match of `faultFrame`) keeps the match functions that these definitions have
in their source modules (comments there); `lake comparator` checks that every constant that the statement reaches is
identical to the one of the proof.
-/

@[expose] public section

-- from QEC/Graph/Basic.lean
section
namespace QEC
open Finset
open scoped symmDiff

/-- Vertices of a decoding graph: the detectors and the boundary vertices `b1`, `b2`. -/
inductive Vx (V : Type*) where
  | det (v : V) : Vx V
  | b1 : Vx V
  | b2 : Vx V
  deriving DecidableEq, Fintype

end QEC
end

-- from QEC/Graph/Basic.lean
section
namespace QEC
open Finset
open scoped symmDiff
section Graph
variable {X : Type*} [DecidableEq X]

/-- The number of edges of `C` at `x`. -/
def vdeg (C : Finset (Sym2 X)) (x : X) : ℕ := #(C.filter (fun e => x ∈ e))

end Graph
end QEC
end

-- from QEC/Graph/Basic.lean
section
namespace QEC
open Finset
open scoped symmDiff
section Boundary
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The boundary `∂C ⊆ V`: detectors of odd degree in `C`. -/
def bd (C : Finset (Sym2 (Vx V))) : Finset V := univ.filter (fun v => Odd (vdeg C (Vx.det v)))

end Boundary
end QEC
end

-- from QEC/Circuit/Frame.lean
section
namespace QEC.Circ

/-- Lattice points. -/
abbrev Pos := ℤ × ℤ

/-- Kinds of lattice points. -/
inductive Kind where
  | none
  | data
  | mx
  | mz
  deriving DecidableEq, Repr

/-- A layout of qubits on the lattice. -/
abbrev Layout := Pos → Kind

/-- A Pauli frame: the `X` and `Z` components at every point. -/
@[ext] structure Frame where
  x : Pos → Bool
  z : Pos → Bool

/-- The empty frame. -/
def Frame.zero : Frame := ⟨fun _ => false, fun _ => false⟩

/-- Offsets of the four CX layers for X-type measure qubits (`dX` in §1.1). -/
def dX : ℕ → Pos
  | 0 => (1, 1)
  | 1 => (-1, 1)
  | 2 => (1, -1)
  | 3 => (-1, -1)
  | _ => (0, 0)

/-- Offsets of the four CX layers for Z-type measure qubits (`dZ` in §1.1). -/
def dZ : ℕ → Pos
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (-1, 1)
  | 3 => (-1, -1)
  | _ => (0, 0)

/-- CX layer `k`: the gates `CX(m → m + dX k)` (X-type `m`, data target) and `CX(m + dZ k → m)` (Z-type `m`, data
control). A target receives the `X` component of its control; a control receives the `Z` component of its target. -/
def cxLayer (L : Layout) (k : ℕ) (F : Frame) : Frame where
  x p := xor (F.x p) (xor (decide (L p = .data ∧ L (p - dX k) = .mx) && F.x (p - dX k))
    (decide (L p = .mz ∧ L (p + dZ k) = .data) && F.x (p + dZ k)))
  z p := xor (F.z p) (xor (decide (L p = .mx ∧ L (p + dX k) = .data) && F.z (p + dX k))
    (decide (L p = .data ∧ L (p - dZ k) = .mz) && F.z (p - dZ k)))

/-- `H` on every X-type measure qubit. -/
def hLayer (L : Layout) (F : Frame) : Frame where
  x p := if L p = .mx then F.z p else F.x p
  z p := if L p = .mx then F.x p else F.z p

/-- Whether `p` is reset in step (S1): measure qubits always, data qubits if `prep` (round 0). -/
def resetAt (L : Layout) (prep : Bool) (p : Pos) : Bool :=
  decide (L p = .mx ∨ L p = .mz) || (prep && decide (L p = .data))

/-- Step (S1): resets clear the frame. -/
def resetLayer (L : Layout) (prep : Bool) (F : Frame) : Frame where
  x p := if resetAt L prep p then false else F.x p
  z p := if resetAt L prep p then false else F.z p

/-- Step `i` of a round (0-indexed). -/
def step (L : Layout) (prep : Bool) : ℕ → Frame → Frame
  | 0 => resetLayer L prep
  | 1 => hLayer L
  | 2 => cxLayer L 0
  | 3 => cxLayer L 1
  | 4 => cxLayer L 2
  | 5 => cxLayer L 3
  | 6 => hLayer L
  | _ => id

/-- Apply steps `i, i+1, …, i+n-1`. -/
def runSteps (L : Layout) (prep : Bool) : ℕ → ℕ → Frame → Frame
  | _, 0, F => F
  | i, n + 1, F => runSteps L prep (i + 1) n (step L prep i F)

/-- The frame at the measurement (S8) of a round that starts with frame `F` (round `≥ 1`). -/
def measFrame (L : Layout) (F : Frame) : Frame := runSteps L false 0 7 F

/-- `X` parity of `f` over the data neighbours of `m`, in the order of the layers (`dZ`). -/
def accZ (L : Layout) (f : Pos → Bool) (m : Pos) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (accZ L f m j) (decide (L (m + dZ j) = .data) && f (m + dZ j))

/-- The parity of `f` over the data neighbours `N(m)`. -/
def nPar (L : Layout) (f : Pos → Bool) (m : Pos) : Bool := accZ L f m 4

end QEC.Circ
end

-- from QEC/Circuit/Record.lean
section
namespace QEC.Circ

/-- The basis of the memory experiment. -/
inductive Basis where
  | Z
  | X
  deriving DecidableEq, Repr

/-- The kind of the measure qubits whose detectors are used (Z-type in basis `Z`). -/
def Basis.sec : Basis → Kind
  | .Z => .mz
  | .X => .mx

/-- The component of the frame read by the final data measurement (`X` for basis `Z`). -/
def Basis.comp : Basis → Frame → Pos → Bool
  | .Z => Frame.x
  | .X => Frame.z

/-- One fault: frame `F0` after step `s` of round `ρ`, plus outcome flips `flip` at (S8) of round `ρ`. -/
structure Event where
  ρ : ℕ
  s : ℕ
  F0 : Frame
  flip : Pos → Bool

end QEC.Circ
end

-- from QEC/Circuit/Record.lean
section
namespace QEC.Circ
namespace Event
variable (L : Layout) (e : Event)

-- `endF` gets its own match function, as in QEC/Circuit/Record.lean (in one file Lean would reuse the
-- identical one of `accZ`)
set_option bootstrap.genMatcherCode false in
/-- The frame at the end of round `ρ + n`. -/
def endF : ℕ → Frame
  | 0 => runSteps L false (e.s + 1) (7 - e.s) e.F0
  | n + 1 => measFrame L (endF n)

/-- The outcome flip of `m` in round `ρ`. -/
def out0 (m : Pos) : Bool :=
  xor (if e.s < 7 then (runSteps L false (e.s + 1) (6 - e.s) e.F0).x m else false) (e.flip m)

/-- The outcome flip `s_{m,r}`. -/
def out (m : Pos) (r : ℕ) : Bool :=
  if r < e.ρ then false
  else if r = e.ρ then e.out0 L m
  else (measFrame L (e.endF L (r - e.ρ - 1))).x m

/-- The flip `f_q` of the final data measurement after `T` rounds. -/
def fin (B : Basis) (T : ℕ) (q : Pos) : Bool := B.comp (e.endF L (T - 1 - e.ρ)) q

end Event
end QEC.Circ
end

-- from QEC/Circuit/Record.lean
section
namespace QEC.Circ

/-- The detector value `D_{m,r}` from outcome flips `out` and final flips `fin` (`T ≥ 1` rounds). -/
def detVal (L : Layout) (T : ℕ) (out : Pos → ℕ → Bool) (fin : Pos → Bool) (m : Pos) (r : ℕ) : Bool :=
  if r = 0 then out m 0
  else if r < T then xor (out m r) (out m (r - 1))
  else xor (out m (T - 1)) (nPar L fin m)

end QEC.Circ
end

-- from QEC/Circuit/Surface.lean
section
namespace QEC.Circ

/-- Data qubits: `x, y ∈ {1, 3, …, 2d-1}`. -/
def IsData (d : ℕ) (p : Pos) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 * (d : ℤ) - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * (d : ℤ) - 1

instance (d : ℕ) : DecidablePred (IsData d) := fun p => by unfold IsData; infer_instance

/-- X type: `x/2 + y/2` odd. -/
def XType (p : Pos) : Prop := (p.1 / 2 + p.2 / 2) % 2 = 1

instance : DecidablePred XType := fun p => by unfold XType; infer_instance

/-- `|N(m)|`, the number of data qubits among the four diagonal neighbours of `m`. -/
def nCount (d : ℕ) (m : Pos) : ℕ :=
  (if IsData d (m + (1, 1)) then 1 else 0) + (if IsData d (m + (1, -1)) then 1 else 0) +
    (if IsData d (m + (-1, 1)) then 1 else 0) + (if IsData d (m + (-1, -1)) then 1 else 0)

/-- Measure qubits (§1.1). -/
def IsMeas (d : ℕ) (m : Pos) : Prop :=
  m.1 % 2 = 0 ∧ m.2 % 2 = 0 ∧ 0 ≤ m.1 ∧ m.1 ≤ 2 * (d : ℤ) ∧ 0 ≤ m.2 ∧ m.2 ≤ 2 * (d : ℤ) ∧ 2 ≤ nCount d m ∧
    ¬ (XType m ∧ (m.1 = 0 ∨ m.1 = 2 * (d : ℤ))) ∧ ¬ (¬ XType m ∧ (m.2 = 0 ∨ m.2 = 2 * (d : ℤ)))

instance (d : ℕ) : DecidablePred (IsMeas d) := fun p => by unfold IsMeas; infer_instance

/-- The layout of distance `d`. -/
def surf (d : ℕ) : Layout := fun p =>
  if IsData d p then .data else if IsMeas d p then (if XType p then .mx else .mz) else .none

end QEC.Circ
end

-- from QEC/Prob/FaultModel.lean
section
namespace QEC
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]

/-- A configuration: at each location, no failure (`none`) or one outcome. -/
abbrev Config (O : L → Type*) := (ℓ : L) → Option (O ℓ)

/-- The distribution of one location. -/
def p1 (μ : (ℓ : L) → O ℓ → ℝ) (ℓ : L) : Option (O ℓ) → ℝ
  | none => 1 - ∑ o, μ ℓ o
  | some o => μ ℓ o

/-- The product probability of a configuration. -/
def cprob (μ : (ℓ : L) → O ℓ → ℝ) (ω : Config O) : ℝ := ∏ ℓ, p1 μ ℓ (ω ℓ)

open scoped Classical in
/-- The probability of an event. -/
noncomputable def Pr (μ : (ℓ : L) → O ℓ → ℝ) (A : Config O → Prop) : ℝ :=
  ∑ ω ∈ univ.filter A, cprob μ ω

/-- A fault model with its decoding graph. -/
structure Model (V : Type*) {L : Type*} (O : L → Type*) where
  /-- probability of each outcome -/
  μ : (ℓ : L) → O ℓ → ℝ
  /-- detectors that change when the outcome is the only failure -/
  sig : (ℓ : L) → O ℓ → Finset V
  /-- whether the logical outcome changes when the outcome is the only failure -/
  lg : (ℓ : L) → O ℓ → Bool
  /-- the edge of the outcome (`none` for an empty signature) -/
  edge : (ℓ : L) → O ℓ → Option (Sym2 (Vx V))

end QEC
end

-- from QEC/Prob/FaultModel.lean
section
namespace QEC
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Model
variable (M : Model V O)

/-- The edges of the decoding graph. -/
def Eg : Finset (Sym2 (Vx V)) := univ.filter (fun e => ∃ ℓ o, M.edge ℓ o = some e)

/-- The edge probability `q_e`: the total probability of the outcomes with edge `e`. -/
def q (e : Sym2 (Vx V)) : ℝ := ∑ ℓ, ∑ o, if M.edge ℓ o = some e then M.μ ℓ o else 0

end Model
end QEC
end

-- from QEC/Circuit/Fault.lean
section
namespace QEC.Circ

/-- Kinds of noise locations. -/
inductive LocKind where
  | prep
  | idle
  | had
  | cx
  | meas
  deriving DecidableEq, Repr

/-- Number of outcomes of a location. -/
def LocKind.nOut : LocKind → ℕ
  | .prep => 1
  | .idle => 3
  | .had => 3
  | .cx => 15
  | .meas => 1

/-- The noise location at `c` in step `s` (0-indexed) of round `ρ`. -/
def locAt (L : Layout) (ρ s : ℕ) (c : Pos) : Option LocKind :=
  if s = 0 then
    (if L c = .mx ∨ L c = .mz then some .prep
     else if L c = .data then (if ρ = 0 then some .prep else some .idle) else none)
  else if s = 1 ∨ s = 6 then
    (if L c = .mx then some .had else if L c = .mz ∨ L c = .data then some .idle else none)
  else if s ≤ 5 then
    (if L c = .mx then (if L (c + dX (s - 2)) = .data then some .cx else some .idle)
     else if L c = .mz then (if L (c + dZ (s - 2)) = .data then some .cx else some .idle)
     else if L c = .data then
       (if L (c - dX (s - 2)) = .mx ∨ L (c - dZ (s - 2)) = .mz then none else some .idle)
     else none)
  else if s = 7 then
    (if L c = .mx ∨ L c = .mz then some .meas else if L c = .data then some .idle else none)
  else none

/-- `X` component of Pauli code `a` (`I, X, Y, Z = 0, 1, 2, 3`). -/
def pX (a : ℕ) : Bool := a == 1 || a == 2

/-- `Z` component of Pauli code `a`. -/
def pZ (a : ℕ) : Bool := a == 2 || a == 3

/-- The frame of Pauli code `a` on the qubit at `c`. -/
def pauliAt (c : Pos) (a : ℕ) : Frame :=
  ⟨fun p => decide (p = c) && pX a, fun p => decide (p = c) && pZ a⟩

/-- Sum of frames. -/
def Frame.add (F G : Frame) : Frame := ⟨fun p => xor (F.x p) (G.x p), fun p => xor (F.z p) (G.z p)⟩

-- the inner match on `B` gets its own match function, as in QEC/Circuit/Fault.lean (in one file Lean would reuse
-- the identical one of `Basis.sec`)
/-- The frame of outcome `o` of a location of kind `lk` at `c` in step `s` (basis `B` for data preparations). -/
def faultFrame (L : Layout) (B : Basis) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : Frame :=
  match lk with
  | .prep => if L c = .data then
      (set_option bootstrap.genMatcherCode false in match B with | .Z => pauliAt c 1 | .X => pauliAt c 3)
    else pauliAt c 1
  | .idle => pauliAt c (o + 1)
  | .had => pauliAt c (o + 1)
  | .cx =>
    if L c = .mx then Frame.add (pauliAt c ((o + 1) / 4)) (pauliAt (c + dX (s - 2)) ((o + 1) % 4))
    else Frame.add (pauliAt (c + dZ (s - 2)) ((o + 1) / 4)) (pauliAt c ((o + 1) % 4))
  | .meas => Frame.zero

/-- The event of outcome `o` of the location of kind `lk` at `c`, step `s`, round `ρ`. -/
def faultEvent (L : Layout) (B : Basis) (ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : Event :=
  ⟨ρ, s, faultFrame L B s c lk o, fun p => decide (lk = .meas) && decide (p = c)⟩

-- `logPts` reuses the match function of the inner match of `faultFrame`, as in QEC/Circuit/Fault.lean
set_option bootstrap.genMatcherCode false in
/-- The points of the logical row (`y = 1` in basis `Z`) or column (`x = 1` in basis `X`), for distance `d`. -/
def logPts (d : ℕ) : Basis → List Pos
  | .Z => (List.range d).map (fun i => ((2 * i + 1 : ℕ), 1))
  | .X => (List.range d).map (fun i => (1, (2 * i + 1 : ℕ)))

/-- The parity of `f` over the logical row/column. -/
def logPar (d : ℕ) (B : Basis) (f : Pos → Bool) : Bool := ((logPts d B).map f).foldl xor false

/-- Detector flips of an in-round outcome. -/
def detFlipIn (L : Layout) (B : Basis) (T ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) (m : Pos) (r : ℕ) : Bool :=
  let e := faultEvent L B ρ s c lk o
  detVal L T (e.out L) (e.fin L B T) m r

/-- Logical flip of an in-round outcome. -/
def logFlipIn (d : ℕ) (B : Basis) (T ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : Bool :=
  let e := faultEvent (surf d) B ρ s c lk o
  logPar d B (e.fin (surf d) B T)

/-- Detector flips of a final measurement error on the data qubit `q`. -/
def detFlipFin (L : Layout) (T : ℕ) (q : Pos) (m : Pos) (r : ℕ) : Bool :=
  detVal L T (fun _ _ => false) (fun p => decide (p = q)) m r

/-- Logical flip of a final measurement error on `q`. -/
def logFlipFin (d : ℕ) (B : Basis) (q : Pos) : Bool := logPar d B (fun p => decide (p = q))

end QEC.Circ
end

-- from QEC/Prob/Tilt.lean
section
namespace QEC
open Finset

/-- The weight `w_e = log((1 - r_e)/r_e)`. -/
noncomputable def wt (r : ℝ) : ℝ := Real.log ((1 - r) / r)

/-- `a = 2 √(q/(1 - q))`. -/
noncomputable def aOf (q : ℝ) : ℝ := 2 * Real.sqrt (q / (1 - q))

end QEC
end

-- from QEC/Decoder/Reduction.lean
section
namespace QEC
open Finset
open scoped symmDiff
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of a set of edges, `w(C) = ∑_{e ∈ C} log((1 - r_e)/r_e)`. -/
noncomputable def wsum {X : Type*} (r : X → ℝ) (C : Finset X) : ℝ := ∑ e ∈ C, wt (r e)

end QEC
end

-- from QEC/Decoder/Reduction.lean
section
namespace QEC
open Finset
open scoped symmDiff
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Model
variable (M : Model V O)

/-- `C` is a set of edges of the decoding graph with `∂C = A` and minimum weight among those. -/
def IsMinimizer (r : Sym2 (Vx V) → ℝ) (A : Finset V) (C : Finset (Sym2 (Vx V))) : Prop :=
  C ⊆ M.Eg ∧ bd C = A ∧ ∀ C' ⊆ M.Eg, bd C' = A → wsum r C ≤ wsum r C'

/-- Admissible weights: `q_e (1 - q_e) ≤ r_e ≤ q_e` on every edge. -/
def Admissible (r : Sym2 (Vx V) → ℝ) : Prop := ∀ e ∈ M.Eg, M.q e * (1 - M.q e) ≤ r e ∧ r e ≤ M.q e

end Model
end QEC
end

-- from QEC/Thm11/Main.lean
section
namespace QEC
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A circuit-level fault model: an outcome `f` occurs with probability `p π(f)`. -/
structure Circuit (V : Type*) {L : Type*} (O : L → Type*) where
  /-- relative probability of each outcome (`1`, `1/3` or `1/15` in §1.2) -/
  π : (ℓ : L) → O ℓ → ℝ
  sig : (ℓ : L) → O ℓ → Finset V
  lg : (ℓ : L) → O ℓ → Bool
  edge : (ℓ : L) → O ℓ → Option (Sym2 (Vx V))

end QEC
end

-- from QEC/Thm11/Main.lean
section
namespace QEC
open Finset
variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Circuit
variable (Cc : Circuit V O)

/-- The fault model at physical error rate `p`. -/
def model (p : ℝ) : Model V O := ⟨fun ℓ o => p * Cc.π ℓ o, Cc.sig, Cc.lg, Cc.edge⟩

end Circuit
end QEC
end

-- from QEC/Circuit/Instance.lean
section
namespace QEC.Circ
open Finset

/-- Points of the box `[0, 2d]²`. -/
abbrev Pt (d : ℕ) := Fin (2 * d + 1) × Fin (2 * d + 1)

/-- The lattice point of a box point. -/
def Pt.pos {d : ℕ} (p : Pt d) : Pos := (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))

/-- In-round noise locations. -/
def InLoc (d T : ℕ) := {x : Fin T × Fin 8 × Pt d // (locAt (surf d) x.1 x.2.1 x.2.2.pos).isSome}

/-- Final measurement locations (data qubits). -/
def FinLoc (d : ℕ) := {q : Pt d // surf d q.pos = .data}

instance (d T : ℕ) : Fintype (InLoc d T) := by unfold InLoc; infer_instance

instance (d T : ℕ) : DecidableEq (InLoc d T) := by unfold InLoc; infer_instance

instance (d : ℕ) : Fintype (FinLoc d) := by unfold FinLoc; infer_instance

instance (d : ℕ) : DecidableEq (FinLoc d) := by unfold FinLoc; infer_instance

/-- All noise locations. -/
abbrev Loc (d T : ℕ) := InLoc d T ⊕ FinLoc d

/-- The kind of a location. -/
def Loc.kind {d T : ℕ} : Loc d T → LocKind
  | .inl x => (locAt (surf d) x.1.1 x.1.2.1 x.1.2.2.pos).get x.2
  | .inr _ => .meas

/-- Outcomes of a location. -/
abbrev Out {d T : ℕ} (ℓ : Loc d T) := Fin ℓ.kind.nOut

/-- Detectors of the sector. -/
def Det (d T : ℕ) (B : Basis) := {v : Pt d × Fin (T + 1) // surf d v.1.pos = B.sec}

instance (d T : ℕ) (B : Basis) : Fintype (Det d T B) := by unfold Det; infer_instance

instance (d T : ℕ) (B : Basis) : DecidableEq (Det d T B) := by unfold Det; infer_instance

/-- Whether outcome `o` of location `ℓ` changes the detector `v`. -/
def flips {d T : ℕ} (B : Basis) (ℓ : Loc d T) (o : Out ℓ) (v : Det d T B) : Bool :=
  match ℓ with
  | .inl x => detFlipIn (surf d) B T x.1.1 x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o v.1.1.pos v.1.2
  | .inr q => detFlipFin (surf d) T q.1.pos v.1.1.pos v.1.2

/-- The signature of an outcome. -/
def sigOf {d T : ℕ} (B : Basis) (ℓ : Loc d T) (o : Out ℓ) : Finset (Det d T B) :=
  univ.filter (fun v => flips B ℓ o v)

/-- The logical effect of an outcome. -/
def lgOf {d T : ℕ} (B : Basis) (ℓ : Loc d T) (o : Out ℓ) : Bool :=
  match ℓ with
  | .inl x => logFlipIn d B T x.1.1 x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o
  | .inr q => logFlipFin d B q.1.pos

/-- The edge of §1.3 for signature `S` and logical effect `l`. -/
noncomputable def edgeOf {V : Type*} [DecidableEq V] (S : Finset V) (l : Bool) : Option (Sym2 (Vx V)) :=
  if h2 : S.card = 2 then
    some s(Vx.det (Classical.choose (Finset.card_eq_two.mp h2)),
      Vx.det (Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2))))
  else if h1 : S.card = 1 then
    some s(Vx.det (Classical.choose (Finset.card_eq_one.mp h1)), if l then Vx.b1 else Vx.b2)
  else none

/-- The circuit of §1 with distance `d`, `T` rounds, basis `B`. -/
noncomputable def circ (d T : ℕ) (B : Basis) : Circuit (Det d T B) (fun ℓ : Loc d T => Out ℓ) where
  π ℓ _ := 1 / (ℓ.kind.nOut : ℝ)
  sig ℓ o := sigOf B ℓ o
  lg ℓ o := lgOf B ℓ o
  edge ℓ o := edgeOf (sigOf B ℓ o) (lgOf B ℓ o)

end QEC.Circ
end

-- from QEC/Circuit/Consequences.lean
section
namespace QEC.Circ
open Finset

/-- The lattice position and layer of a detector. -/
def Det.pos {d T : ℕ} {B : Basis} (u : Det d T B) : Pos := u.1.1.pos

/-- The layer of a detector. -/
def Det.lay {d T : ℕ} {B : Basis} (u : Det d T B) : ℕ := u.1.2

end QEC.Circ
end

-- from QEC/Circuit/Experiment.lean
section
namespace QEC.Circ
open Finset

/-- XOR of a list of frames. -/
def xorL (l : List Frame) : Frame := l.foldr Frame.add Frame.zero

/-- Global step `g = 8ρ + s`: step `s` of round `ρ` (round 0 prepares the data qubits in step (S1)). -/
def stepG (L : Layout) (g : ℕ) : Frame → Frame := step L (decide (g < 8)) (g % 8)

/-- The run that adds the frame `inj g` after the global step `g`, starting from the empty frame. -/
def runInj (L : Layout) (inj : ℕ → Frame) : ℕ → Frame
  | g + 1 => Frame.add (stepG L (g + 1) (runInj L inj g)) (inj (g + 1))
  | 0 => Frame.add (stepG L 0 Frame.zero) (inj 0)

/-- The single injection of `F0` after the global step `g₀`. -/
def single (g₀ : ℕ) (F0 : Frame) : ℕ → Frame := fun g => if g = g₀ then F0 else Frame.zero

end QEC.Circ
end

-- from QEC/Circuit/Experiment2.lean
section
namespace QEC.Circ
open Finset

/-- XOR of a Boolean function over a list. -/
def xorB {α : Type*} (l : List α) (f : α → Bool) : Bool := (l.map f).foldr xor false

end QEC.Circ
end

-- from QEC/Circuit/Experiment2.lean
section
namespace QEC.Circ
open Finset
variable {d T : ℕ}

/-- The global time of an in-round location. -/
def InLoc.time (x : InLoc d T) : ℕ := 8 * (x.1.1 : ℕ) + (x.1.2.1 : ℕ)

/-- The event of an in-round outcome. -/
def evOf (B : Basis) (x : InLoc d T) (o : Out (.inl x : Loc d T)) : Event :=
  faultEvent (surf d) B x.1.1 x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o

/-- The frame injected by location `ℓ` in state `oo` (only occurring in-round outcomes inject a frame). -/
def occInj (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → ℕ → Frame
  | .inl x, some o => single x.time (faultFrame (surf d) B x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o)
  | _, _ => fun _ => Frame.zero

/-- The measurement-error flip of location `ℓ` in state `oo` on the outcome of `m` in round `ρ`. -/
def mflipOf (B : Basis) : (ℓ : Loc d T) → Option (Out ℓ) → Pos → ℕ → Bool
  | .inl x, some o, m, ρ => decide ((x.1.1 : ℕ) = ρ) && (evOf B x o).flip m
  | _, _, _, _ => false

/-- The final-measurement flip of location `ℓ` in state `oo` on the data qubit `q`. -/
def fflipOf : (ℓ : Loc d T) → Option (Out ℓ) → Pos → Bool
  | .inr q, some _, p => decide (p = q.1.pos)
  | _, _, _ => false

/-- The list of all locations. -/
noncomputable def locList (d T : ℕ) : List (Loc d T) := (Finset.univ : Finset (Loc d T)).toList

/-- The frames injected by a configuration after the global step `g`. -/
noncomputable def injω (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (g : ℕ) : Frame :=
  xorL ((locList d T).map (fun ℓ => occInj B ℓ (ω ℓ) g))

/-- **The measurement record** of the experiment with the faults `ω`: `s_{m,ρ}`. -/
noncomputable def physOut (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (m : Pos) (ρ : ℕ) : Bool :=
  xor ((runInj (surf d) (injω B ω) (8 * ρ + 6)).x m) (xorB (locList d T) (fun ℓ => mflipOf B ℓ (ω ℓ) m ρ))

/-- **The final data measurement** `f_q`. -/
noncomputable def physFin (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (q : Pos) : Bool :=
  xor (B.comp (runInj (surf d) (injω B ω) (8 * T - 1)) q) (xorB (locList d T) (fun ℓ => fflipOf ℓ (ω ℓ) q))

/-- **The detector values** of the experiment (§1.1). -/
noncomputable def physDet (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) (v : Det d T B) : Bool :=
  detVal (surf d) T (physOut B ω) (physFin B ω) v.pos v.lay

/-- **The logical outcome flip** of the experiment. -/
noncomputable def physLog (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) : Bool := logPar d B (physFin B ω)

end QEC.Circ
end

-- from QEC/Circuit/Final.lean
section
namespace QEC.Circ
open Finset
variable {d T : ℕ}

/-- The detectors equal to `1` in the experiment with faults `ω`. -/
noncomputable def physSyn (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) : Finset (Det d T B) :=
  univ.filter (fun v => physDet B ω v = true)

/-- **The failure probability of the memory experiment.** -/
noncomputable def PfailExp (d T : ℕ) (B : Basis) (p : ℝ) (r : Sym2 (Vx (Det d T B)) → ℝ) : ℝ :=
  Pr ((circ d T B).model p).μ (fun ω => ∃ C, ((circ d T B).model p).IsMinimizer r (physSyn B ω) C ∧
    ¬ (Odd (vdeg C .b1) ↔ physLog B ω = true))

end QEC.Circ
end

-- the compared statement
namespace QEC.Circ

/-- **Theorem 1.1** of the paper (the kernel version of the paper's Lean development, `QEC/Checks/Thm11V3.lean`): for
the memory experiment of §1 with odd `d ≥ 3`, `T ≥ 1`, basis `B`, noise rate `0 < p ≤ 1.04·10⁻³` and admissible
weights, the failure probability is at most `((T+1)(d+1)/2)·2√(c_max p/(1-c_max p))·λ^(d-1)/(1-λ)` and at most
`0.104 (T+1)(d+1) λ^d/(1-λ)`, where `λ = 31√p` and `c_max = 154/15`. -/
theorem thm11_circuit_kernel (B : Basis) (d T : ℕ) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx (Det d T B)) → ℝ)
    (hr : ((circ d T B).model p).Admissible r) :
    PfailExp d T B p r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      PfailExp d T B p r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) := by
  sorry

end QEC.Circ

end
