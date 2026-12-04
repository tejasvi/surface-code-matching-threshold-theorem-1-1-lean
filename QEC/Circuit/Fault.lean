module

public import QEC.Circuit.Surface

@[expose] public section

/-!
# Noise locations and fault outcomes (§1.2)

`locAt L ρ s c` is the noise location at point `c` in step `s` (0-indexed) of round `ρ`:

* (S1) reset of a measure qubit, or preparation of a data qubit in round 0: one outcome (`X` after a reset to `|0⟩`,
  `Z` after a preparation of `|+⟩`); a data qubit is idle in (S1) of the other rounds;
* (S2), (S7): `H` on X-type measure qubits; Z-type measure and data qubits are idle;
* (S3)–(S6): a CX gate, indexed by its measure qubit (15 outcomes); measure and data qubits without a partner are idle;
* (S8): measurement of a measure qubit (one outcome: the reported value is flipped); data qubits are idle.

Idle and `H` locations have the three outcomes `X, Y, Z`; a CX location has the fifteen non-identity two-qubit
Paulis (code `o + 1 = 4a + b`: control gets Pauli `a`, target Pauli `b`, with `I, X, Y, Z = 0, 1, 2, 3`).
The final measurement of each data qubit is a location with one outcome.
-/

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

theorem LocKind.nOut_pos (k : LocKind) : 0 < k.nOut := by cases k <;> decide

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

/-- The frame of outcome `o` of a location of kind `lk` at `c` in step `s` (basis `B` for data preparations). -/
def faultFrame (L : Layout) (B : Basis) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : Frame :=
  match lk with
  | .prep => if L c = .data then (match B with | .Z => pauliAt c 1 | .X => pauliAt c 3) else pauliAt c 1
  | .idle => pauliAt c (o + 1)
  | .had => pauliAt c (o + 1)
  | .cx =>
    if L c = .mx then Frame.add (pauliAt c ((o + 1) / 4)) (pauliAt (c + dX (s - 2)) ((o + 1) % 4))
    else Frame.add (pauliAt (c + dZ (s - 2)) ((o + 1) / 4)) (pauliAt c ((o + 1) % 4))
  | .meas => Frame.zero

/-- The event of outcome `o` of the location of kind `lk` at `c`, step `s`, round `ρ`. -/
def faultEvent (L : Layout) (B : Basis) (ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : Event :=
  ⟨ρ, s, faultFrame L B s c lk o, fun p => decide (lk = .meas) && decide (p = c)⟩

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

/-- The signature formula for in-round outcomes (`ρ < T`, `m` a sector measure qubit, `r ≤ T`). -/
theorem detFlipIn_eq (L : Layout) (B : Basis) (T ρ s : ℕ) (hρ : ρ < T) (c : Pos) (lk : LocKind) (o : ℕ)
    (m : Pos) (hm : L m = B.sec) (r : ℕ) (hr : r ≤ T) :
    detFlipIn L B T ρ s c lk o m r =
      let e := faultEvent L B ρ s c lk o
      if r = ρ then e.out0 L m else if r = ρ + 1 then xor (e.out0 L m) (e.bPar L B m) else false :=
  Event.detVal_event L _ B T hρ m hm r hr

/-- Final measurement errors change only the last layer: `D_{m,T}` iff `q ∈ N(m)`. -/
theorem detFlipFin_eq (L : Layout) (T : ℕ) (hT : 1 ≤ T) (q m : Pos) (r : ℕ) (hr : r ≤ T) :
    detFlipFin L T q m r = if r = T then nPar L (fun p => decide (p = q)) m else false := by
  unfold detFlipFin detVal
  by_cases h0 : r = 0
  · subst h0
    simp [show (0 : ℕ) ≠ T by omega]
  · by_cases hT' : r < T
    · simp [h0, hT', show r ≠ T by omega]
    · have : r = T := by omega
      subst this
      simp [h0]

end QEC.Circ
