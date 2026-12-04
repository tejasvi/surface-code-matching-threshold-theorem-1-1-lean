module

public import Mathlib.Tactic

@[expose] public section

/-!
# Pauli-frame semantics of the syndrome-extraction round (§1.1, §3)

A layout assigns to every lattice point `p : ℤ × ℤ` a kind: no qubit, data qubit, or measure qubit of X or Z type.
A Pauli frame is a pair of Boolean functions (`X` and `Z` components). One round has eight steps
(0-indexed here: step `0` is (S1)):

* step 0 (S1): reset of the measure qubits (and of the data qubits in round 0 of the experiment);
* steps 1 and 6 (S2, S7): `H` on the X-type measure qubits;
* steps 2–5 (S3–S6): CX layer `k = 0,1,2,3`: `CX(m → m + dX k)` for X-type `m`, `CX(m + dZ k → m)` for Z-type `m`;
* step 7 (S8): measurement of the measure qubits in the `Z` basis (the frame is unchanged; the outcome flip of `m`
  is the `X` component at `m`).

A CX gate copies `X` from control to target and `Z` from target to control; `H` exchanges `X` and `Z`; a reset
clears both. The definitions are local: every update at `p` reads the layout and the frame within distance 1.
-/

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

theorem runSteps_succ (L : Layout) (prep : Bool) (i n : ℕ) (F : Frame) :
    runSteps L prep i (n + 1) F = runSteps L prep (i + 1) n (step L prep i F) := rfl

/-- The frame at the measurement (S8) of a round that starts with frame `F` (round `≥ 1`). -/
def measFrame (L : Layout) (F : Frame) : Frame := runSteps L false 0 7 F

/-! ## The round decomposition: a data frame is invariant and is read as parities -/

/-- `X` parity of `f` over the data neighbours of `m`, in the order of the layers (`dZ`). -/
def accZ (L : Layout) (f : Pos → Bool) (m : Pos) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (accZ L f m j) (decide (L (m + dZ j) = .data) && f (m + dZ j))

/-- The same in the order `dX`. -/
def accX (L : Layout) (f : Pos → Bool) (m : Pos) : ℕ → Bool
  | 0 => false
  | j + 1 => xor (accX L f m j) (decide (L (m + dX j) = .data) && f (m + dX j))

/-- The parity of `f` over the data neighbours `N(m)`. -/
def nPar (L : Layout) (f : Pos → Bool) (m : Pos) : Bool := accZ L f m 4

theorem accX_four (L : Layout) (f : Pos → Bool) (m : Pos) : accX L f m 4 = nPar L f m := by
  have key : ∀ a b c e : Bool, xor (xor (xor (xor false a) b) c) e = xor (xor (xor (xor false a) c) b) e := by
    decide
  simp only [nPar, accX, accZ, dX, dZ]
  exact key _ _ _ _

@[simp] theorem hLayer_x (L : Layout) (F : Frame) (p : Pos) :
    (hLayer L F).x p = if L p = .mx then F.z p else F.x p := rfl

@[simp] theorem hLayer_z (L : Layout) (F : Frame) (p : Pos) :
    (hLayer L F).z p = if L p = .mx then F.x p else F.z p := rfl

/-- The invariant during the CX layers of a round entered with frame `F`. -/
def RoundInv (L : Layout) (F G : Frame) (j : ℕ) : Prop :=
  ∀ p, (L p = .data → G.x p = F.x p ∧ G.z p = F.z p) ∧
    (L p = .mz → G.z p = false ∧ G.x p = accZ L F.x p j) ∧
    (L p = .mx → G.x p = false ∧ G.z p = accX L F.z p j)

theorem roundInv_start (L : Layout) (F : Frame) :
    RoundInv L F (hLayer L (resetLayer L false F)) 0 := by
  intro p
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [hLayer, resetLayer, resetAt, h]
  · simp [hLayer, resetLayer, resetAt, h, accZ]
  · simp [hLayer, resetLayer, resetAt, h, accX]

theorem roundInv_cx (L : Layout) (F G : Frame) (j : ℕ) (h : RoundInv L F G j) :
    RoundInv L F (cxLayer L j G) (j + 1) := by
  intro p
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · have h1 := (h p).1 hp
    constructor
    · by_cases hc : L (p - dX j) = .mx
      · have := ((h (p - dX j)).2.2 hc).1
        simp [cxLayer, hp, hc, this, h1.1]
      · simp [cxLayer, hp, hc, h1.1]
    · by_cases hc : L (p - dZ j) = .mz
      · have := ((h (p - dZ j)).2.1 hc).1
        simp [cxLayer, hp, hc, this, h1.2]
      · simp [cxLayer, hp, hc, h1.2]
  · have h1 := (h p).2.1 hp
    constructor
    · simp [cxLayer, hp, h1.1]
    · by_cases hc : L (p + dZ j) = .data
      · have := ((h (p + dZ j)).1 hc).1
        simp [cxLayer, hp, hc, this, h1.2, accZ]
      · simp [cxLayer, hp, hc, h1.2, accZ]
  · have h1 := (h p).2.2 hp
    constructor
    · simp [cxLayer, hp, h1.1]
    · by_cases hc : L (p + dX j) = .data
      · have := ((h (p + dX j)).1 hc).2
        simp [cxLayer, hp, hc, this, h1.2, accX]
      · simp [cxLayer, hp, hc, h1.2, accX]

theorem measFrame_eq (L : Layout) (F : Frame) :
    measFrame L F = hLayer L (cxLayer L 3 (cxLayer L 2 (cxLayer L 1 (cxLayer L 0
      (hLayer L (resetLayer L false F)))))) := rfl

/-- **Round decomposition.** In a round `≥ 1`, the data part of the frame does not change. -/
theorem measFrame_data (L : Layout) (F : Frame) (p : Pos) (hp : L p = .data) :
    (measFrame L F).x p = F.x p ∧ (measFrame L F).z p = F.z p := by
  have h4 := roundInv_cx L F _ 3 (roundInv_cx L F _ 2 (roundInv_cx L F _ 1
    (roundInv_cx L F _ 0 (roundInv_start L F))))
  have := (h4 p).1 hp
  have hnx : ¬ L p = .mx := by rw [hp]; decide
  rw [measFrame_eq, hLayer_x, hLayer_z, if_neg hnx, if_neg hnx]
  exact this

/-- **Round decomposition.** In a round `≥ 1`, a Z-type measure qubit reads the `X` parity of the data frame over
its neighbours. -/
theorem measFrame_mz (L : Layout) (F : Frame) (m : Pos) (hm : L m = .mz) :
    (measFrame L F).x m = nPar L F.x m := by
  have h4 := roundInv_cx L F _ 3 (roundInv_cx L F _ 2 (roundInv_cx L F _ 1
    (roundInv_cx L F _ 0 (roundInv_start L F))))
  have := (h4 m).2.1 hm
  have hnx : ¬ L m = .mx := by rw [hm]; decide
  rw [measFrame_eq, hLayer_x, if_neg hnx]
  exact this.2

/-- **Round decomposition.** In a round `≥ 1`, an X-type measure qubit reads the `Z` parity of the data frame over
its neighbours. -/
theorem measFrame_mx (L : Layout) (F : Frame) (m : Pos) (hm : L m = .mx) :
    (measFrame L F).x m = nPar L F.z m := by
  have h4 := roundInv_cx L F _ 3 (roundInv_cx L F _ 2 (roundInv_cx L F _ 1
    (roundInv_cx L F _ 0 (roundInv_start L F))))
  have := (h4 m).2.2 hm
  rw [measFrame_eq, hLayer_x, if_pos hm]
  exact this.2.trans (accX_four L F.z m)

/-! ## Locality: agreement of layouts near the support -/

/-- `p` lies within ℓ∞-distance `j` of `c`. -/
def near (c : Pos) (j : ℤ) (p : Pos) : Prop :=
  c.1 - j ≤ p.1 ∧ p.1 ≤ c.1 + j ∧ c.2 - j ≤ p.2 ∧ p.2 ≤ c.2 + j

/-- `F` vanishes outside the ball `B(c, j)`. -/
def SuppIn (F : Frame) (c : Pos) (j : ℤ) : Prop := ∀ p, ¬ near c j p → F.x p = false ∧ F.z p = false

/-- Two layouts agree on the ball `B(c, j)`. -/
def AgreeOn (L₁ L₂ : Layout) (c : Pos) (j : ℤ) : Prop := ∀ p, near c j p → L₁ p = L₂ p

theorem AgreeOn.mono {L₁ L₂ : Layout} {c : Pos} {j j' : ℤ} (h : AgreeOn L₁ L₂ c j) (hj : j' ≤ j) :
    AgreeOn L₁ L₂ c j' := fun p hp => h p (by unfold near at *; omega)

theorem SuppIn.mono {F : Frame} {c : Pos} {j j' : ℤ} (h : SuppIn F c j) (hj : j ≤ j') : SuppIn F c j' :=
  fun p hp => h p (fun h' => hp (by unfold near at *; omega))

theorem dX_bound (k : ℕ) : -1 ≤ (dX k).1 ∧ (dX k).1 ≤ 1 ∧ -1 ≤ (dX k).2 ∧ (dX k).2 ≤ 1 := by
  rcases k with _ | _ | _ | _ | k <;> simp [dX]

theorem dZ_bound (k : ℕ) : -1 ≤ (dZ k).1 ∧ (dZ k).1 ≤ 1 ∧ -1 ≤ (dZ k).2 ∧ (dZ k).2 ≤ 1 := by
  rcases k with _ | _ | _ | _ | k <;> simp [dZ]

/-- A guarded term reading `f` at `q`: it agrees for two layouts if the guard reads the layouts only at `p` and
`q`, and vanishes when `q` is outside the support. -/
theorem guard_agree {L₁ L₂ : Layout} {c : Pos} {j : ℤ} {F : Pos → Bool} (hF : ∀ q, ¬ near c j q → F q = false)
    (hL : AgreeOn L₁ L₂ c (j + 1)) {p q : Pos} (hpq : near q 1 p) (a b : Kind) :
    (decide (L₁ p = a ∧ L₁ q = b) && F q) = (decide (L₂ p = a ∧ L₂ q = b) && F q) := by
  by_cases hq : near c j q
  · have h1 : L₁ q = L₂ q := hL q (by unfold near at *; omega)
    have h2 : L₁ p = L₂ p := hL p (by unfold near at *; omega)
    rw [h1, h2]
  · simp [hF q hq]

theorem near_sub_dX (p : Pos) (k : ℕ) : near (p - dX k) 1 p := by
  have := dX_bound k
  simp only [near, Prod.fst_sub, Prod.snd_sub]
  omega

theorem near_add_dX (p : Pos) (k : ℕ) : near (p + dX k) 1 p := by
  have := dX_bound k
  simp only [near, Prod.fst_add, Prod.snd_add]
  omega

theorem near_sub_dZ (p : Pos) (k : ℕ) : near (p - dZ k) 1 p := by
  have := dZ_bound k
  simp only [near, Prod.fst_sub, Prod.snd_sub]
  omega

theorem near_add_dZ (p : Pos) (k : ℕ) : near (p + dZ k) 1 p := by
  have := dZ_bound k
  simp only [near, Prod.fst_add, Prod.snd_add]
  omega

/-- A CX layer: agreement of the layouts on `B(c, j+1)` and support in `B(c, j)` give equal frames, with support in
`B(c, j+1)`. -/
theorem cxLayer_agree {L₁ L₂ : Layout} {c : Pos} {j : ℤ} (k : ℕ) {F : Frame} (hF : SuppIn F c j)
    (hL : AgreeOn L₁ L₂ c (j + 1)) :
    cxLayer L₁ k F = cxLayer L₂ k F ∧ SuppIn (cxLayer L₁ k F) c (j + 1) := by
  have hFx : ∀ q, ¬ near c j q → F.x q = false := fun q hq => (hF q hq).1
  have hFz : ∀ q, ¬ near c j q → F.z q = false := fun q hq => (hF q hq).2
  refine ⟨?_, ?_⟩
  · ext p
    · simp only [cxLayer]
      rw [guard_agree hFx hL (near_sub_dX p k), guard_agree hFx hL (near_add_dZ p k)]
    · simp only [cxLayer]
      rw [guard_agree hFz hL (near_add_dX p k), guard_agree hFz hL (near_sub_dZ p k)]
  · intro p hp
    have hp' : ¬ near c j p := fun h => hp (by unfold near at *; omega)
    have far : ∀ q, near q 1 p → ¬ near c j q := by
      intro q hq hcq
      exact hp (by unfold near at *; omega)
    simp only [cxLayer, hFx p hp', hFz p hp', hFx _ (far _ (near_sub_dX p k)),
      hFx _ (far _ (near_add_dZ p k)), hFz _ (far _ (near_add_dX p k)), hFz _ (far _ (near_sub_dZ p k)),
      Bool.and_false, Bool.xor_false, and_self]

theorem hLayer_agree {L₁ L₂ : Layout} {c : Pos} {j : ℤ} {F : Frame} (hF : SuppIn F c j)
    (hL : AgreeOn L₁ L₂ c j) : hLayer L₁ F = hLayer L₂ F ∧ SuppIn (hLayer L₁ F) c j := by
  refine ⟨?_, ?_⟩
  · ext p
    · by_cases hp : near c j p
      · simp [hLayer, hL p hp]
      · simp [hLayer, (hF p hp).1, (hF p hp).2]
    · by_cases hp : near c j p
      · simp [hLayer, hL p hp]
      · simp [hLayer, (hF p hp).1, (hF p hp).2]
  · intro p hp
    simp [hLayer, (hF p hp).1, (hF p hp).2]

theorem resetLayer_agree {L₁ L₂ : Layout} {c : Pos} {j : ℤ} (prep : Bool) {F : Frame} (hF : SuppIn F c j)
    (hL : AgreeOn L₁ L₂ c j) : resetLayer L₁ prep F = resetLayer L₂ prep F ∧ SuppIn (resetLayer L₁ prep F) c j := by
  refine ⟨?_, ?_⟩
  · ext p
    · by_cases hp : near c j p
      · simp [resetLayer, resetAt, hL p hp]
      · simp [resetLayer, (hF p hp).1]
    · by_cases hp : near c j p
      · simp [resetLayer, resetAt, hL p hp]
      · simp [resetLayer, (hF p hp).2]
  · intro p hp
    simp [resetLayer, (hF p hp).1, (hF p hp).2]

/-- The number of CX layers among steps `i, …, i+n-1`. -/
def cxCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => (if 2 ≤ i ∧ i ≤ 5 then 1 else 0) + cxCount (i + 1) n

theorem cxCount_succ (i n : ℕ) :
    cxCount i (n + 1) = (if 2 ≤ i ∧ i ≤ 5 then 1 else 0) + cxCount (i + 1) n := rfl

theorem cxCount_le' : ∀ (n i : ℕ), cxCount i n ≤ 6 - max i 2
  | 0, _ => Nat.zero_le _
  | n + 1, i => by
    have := cxCount_le' n (i + 1)
    rw [cxCount_succ]
    split_ifs with h <;> omega

theorem cxCount_le (i n : ℕ) : cxCount i n ≤ 4 := by
  have := cxCount_le' n i
  omega

/-- **Light cone of one round.** If two layouts agree on `B(c, j + cxCount i n)` and the frame vanishes outside
`B(c, j)`, then steps `i, …, i+n-1` give the same frame in both layouts, vanishing outside `B(c, j + cxCount i n)`. -/
theorem runSteps_agree {L₁ L₂ : Layout} {c : Pos} (prep : Bool) :
    ∀ (n i : ℕ) (j : ℤ) (F : Frame), SuppIn F c j → AgreeOn L₁ L₂ c (j + cxCount i n) →
      runSteps L₁ prep i n F = runSteps L₂ prep i n F ∧
        SuppIn (runSteps L₁ prep i n F) c (j + cxCount i n) := by
  intro n
  induction n with
  | zero =>
    intro i j F hF _
    refine ⟨rfl, ?_⟩
    simp only [runSteps, cxCount, Nat.cast_zero, add_zero]
    exact hF
  | succ n ih =>
    intro i j F hF hL
    rw [cxCount_succ] at hL ⊢
    simp only [runSteps_succ]
    by_cases hcx : 2 ≤ i ∧ i ≤ 5
    · simp only [hcx, and_self, if_true, Nat.cast_add, Nat.cast_one] at hL ⊢
      obtain ⟨k, hk⟩ : ∃ k, i = k + 2 ∧ k ≤ 3 := ⟨i - 2, by omega, by omega⟩
      have hstep : step L₁ prep i F = cxLayer L₁ k F ∧ step L₂ prep i F = cxLayer L₂ k F := by
        obtain ⟨rfl, hk3⟩ := hk
        interval_cases k <;> exact ⟨rfl, rfl⟩
      have hL1 : AgreeOn L₁ L₂ c (j + 1) := hL.mono (by have := cxCount_le (i + 1) n; omega)
      obtain ⟨heq, hsupp⟩ := cxLayer_agree k hF hL1
      rw [hstep.1, hstep.2, ← heq]
      have := ih (i + 1) (j + 1) _ hsupp (by convert hL using 1; ring)
      convert this using 2 <;> ring
    · simp only [hcx, if_false, Nat.cast_zero, zero_add] at hL ⊢
      have hL0 : AgreeOn L₁ L₂ c j := hL.mono (by omega)
      have key : step L₁ prep i F = step L₂ prep i F ∧ SuppIn (step L₁ prep i F) c j := by
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · exact resetLayer_agree prep hF hL0
          · exact hLayer_agree hF hL0
        · have hi6 : 6 ≤ i := by omega
          rcases Nat.eq_or_lt_of_le hi6 with rfl | hi7
          · exact hLayer_agree hF hL0
          · obtain ⟨t, rfl⟩ : ∃ t, i = t + 7 := ⟨i - 7, by omega⟩
            exact ⟨rfl, hF⟩
      rw [← key.1]
      exact ih (i + 1) j _ key.2 hL

/-! ## Translation equivariance -/

/-- The layout translated by `τ`: `(L.shift τ) p = L (p + τ)`. -/
def Layout.shift (L : Layout) (τ : Pos) : Layout := fun p => L (p + τ)

/-- The frame translated by `τ`. -/
def Frame.shift (F : Frame) (τ : Pos) : Frame := ⟨fun p => F.x (p + τ), fun p => F.z (p + τ)⟩

theorem cxLayer_shift (L : Layout) (k : ℕ) (F : Frame) (τ : Pos) :
    cxLayer (L.shift τ) k (F.shift τ) = (cxLayer L k F).shift τ := by
  ext p
  · have e1 : p - dX k + τ = p + τ - dX k := by abel
    have e2 : p + dZ k + τ = p + τ + dZ k := by abel
    simp only [cxLayer, Layout.shift, Frame.shift, e1, e2]
  · have e1 : p + dX k + τ = p + τ + dX k := by abel
    have e2 : p - dZ k + τ = p + τ - dZ k := by abel
    simp only [cxLayer, Layout.shift, Frame.shift, e1, e2]

theorem step_shift (L : Layout) (prep : Bool) (i : ℕ) (F : Frame) (τ : Pos) :
    step (L.shift τ) prep i (F.shift τ) = (step L prep i F).shift τ := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · exact cxLayer_shift L 0 F τ
  · exact cxLayer_shift L 1 F τ
  · exact cxLayer_shift L 2 F τ
  · exact cxLayer_shift L 3 F τ
  · rfl
  · rfl

theorem runSteps_shift (L : Layout) (prep : Bool) (τ : Pos) :
    ∀ (n i : ℕ) (F : Frame), runSteps (L.shift τ) prep i n (F.shift τ) = (runSteps L prep i n F).shift τ := by
  intro n
  induction n with
  | zero => intro i F; rfl
  | succ n ih =>
    intro i F
    simp only [runSteps_succ, step_shift, ih]

end QEC.Circ
