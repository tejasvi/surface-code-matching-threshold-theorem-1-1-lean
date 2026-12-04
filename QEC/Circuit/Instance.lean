module

public import QEC.Circuit.Fault
public import QEC.Thm11.Main

@[expose] public section

/-!
# The circuit of §1 as a `Circuit` (Theorem 1.1 interface)

For distance `d`, `T` rounds and basis `B`:
* locations: in-round locations `(ρ, s, c)` with `locAt (surf d) ρ s c ≠ none`, and the final measurements of the
  data qubits; outcomes `Fin nOut`, `π = 1/nOut` (§1.2);
* detectors: `(m, r)` with `m` a measure qubit of the sector (`B.sec`) and `r ≤ T`;
* `sig`: the detectors changed by the outcome alone (`detFlipIn`, `detFlipFin`: frame semantics of §1.1);
* `lg`: whether the logical outcome changes;
* `edge`: the edge of §1.3 (`edgeOf`): the two detectors if `|σ| = 2`; the detector and `b1` (if `lg`) or `b2` if
  `|σ| = 1`; no edge if `σ = ∅` (or if `|σ| > 2`, which the checks exclude).
-/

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

/-! ## The edge encoding from the per-outcome properties -/

theorem edgeOf_spec {V : Type*} [DecidableEq V] (S : Finset V) (l : Bool) (hS : S.card ≤ 2)
    (hl1 : l = true → S.card = 1) :
    (∀ v, v ∈ S ↔ ∃ e, edgeOf S l = some e ∧ Vx.det v ∈ e) ∧
    (l = true ↔ ∃ e, edgeOf S l = some e ∧ Vx.b1 ∈ e) ∧
    (∀ e, edgeOf S l = some e → ¬ e.IsDiag) ∧ edgeOf S l ≠ some s(Vx.b1, Vx.b2) := by
  classical
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hl : l = false := by
      cases l
      · rfl
      · have := hl1 rfl; omega
    have hnone : edgeOf S l = none := by
      unfold edgeOf
      rw [dif_neg (by omega), dif_neg (by omega)]
    rw [hnone]
    simp [hS0, hl]
  · rcases Nat.eq_or_lt_of_le h1 with h1 | h2
    · -- one detector
      have h1' : S.card = 1 := h1.symm
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1'
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp h1')
      set u := Classical.choose (Finset.card_eq_one.mp h1')
      have hua : u = a := by
        have : S = {u} := hspec
        rw [ha] at this
        exact (Finset.singleton_inj.mp this).symm
      have hedge : edgeOf S l = some s(Vx.det u, if l then Vx.b1 else Vx.b2) := by
        unfold edgeOf
        rw [dif_neg (by omega), dif_pos h1']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v
        rw [hedge, ha, hua]
        cases l <;> simp [Sym2.mem_iff]
      · rw [hedge]
        cases l <;> simp [Sym2.mem_iff]
      · intro e he
        rw [hedge] at he
        cases he
        cases l <;> simp
      · rw [hedge]
        cases l <;> simp
    · -- two detectors
      have h2' : S.card = 2 := by omega
      have hc := Finset.card_eq_two.mp h2'
      have hx := Classical.choose_spec hc
      obtain ⟨hxy, hSxy⟩ := Classical.choose_spec hx
      have hedge : edgeOf S l = some s(Vx.det (Classical.choose hc), Vx.det (Classical.choose hx)) := by
        unfold edgeOf
        rw [dif_pos h2']
      have hl : l = false := by
        cases l
        · rfl
        · have := hl1 rfl; omega
      have hmem : ∀ v, v ∈ S ↔ v = Classical.choose hc ∨ v = Classical.choose hx := fun v => by
        have := Finset.ext_iff.mp hSxy v
        simpa using this
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v
        rw [hmem v, hedge]
        simp [Sym2.mem_iff]
      · rw [hedge, hl]
        simp [Sym2.mem_iff]
      · intro e he
        rw [hedge] at he
        cases he
        simp [hxy]
      · rw [hedge]
        simp

end QEC.Circ
