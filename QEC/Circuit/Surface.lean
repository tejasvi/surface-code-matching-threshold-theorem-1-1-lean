module

public import QEC.Circuit.Record

@[expose] public section

/-!
# The rotated surface code layout (§1.1) and the window lemma

`surf d` is the layout of distance `d`: data qubits at the odd points of `[1, 2d-1]²`, measure qubits at the even
points `m` of `[0, 2d]²` with `|N(m)| ≥ 2`, except X-type points with `x ∈ {0, 2d}` and Z-type points with
`y ∈ {0, 2d}`; `m` has X type iff `x/2 + y/2` is odd.

`surf_window`: the layout near `p` for distance `d` equals the layout near `p'` for distance `d'` when `p' - p` is a
multiple of 4 in each coordinate and, for each of the four sides, the distances of `p` and `p'` to that side are
equal or both exceed the window radius plus one. This is the basis of the reduction to small distances (Lemma 2.3).
-/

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

/-- Measure qubits without `|N(m)|`: the corners are the even points with `|N(m)| < 2`. -/
def IsMeas' (d : ℕ) (m : Pos) : Prop :=
  m.1 % 2 = 0 ∧ m.2 % 2 = 0 ∧ 0 ≤ m.1 ∧ m.1 ≤ 2 * (d : ℤ) ∧ 0 ≤ m.2 ∧ m.2 ≤ 2 * (d : ℤ) ∧
    ¬ ((m.1 = 0 ∨ m.1 = 2 * (d : ℤ)) ∧ (m.2 = 0 ∨ m.2 = 2 * (d : ℤ))) ∧
    ¬ (XType m ∧ (m.1 = 0 ∨ m.1 = 2 * (d : ℤ))) ∧ ¬ (¬ XType m ∧ (m.2 = 0 ∨ m.2 = 2 * (d : ℤ)))

instance (d : ℕ) : DecidablePred (IsMeas' d) := fun p => by unfold IsMeas'; infer_instance

theorem isMeas_iff (d : ℕ) (hd : 1 ≤ d) (m : Pos) : IsMeas d m ↔ IsMeas' d m := by
  unfold IsMeas IsMeas' nCount
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
    intro hc
    revert h7
    simp only [IsData, Prod.fst_add, Prod.snd_add]
    split_ifs <;> omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
    simp only [IsData, Prod.fst_add, Prod.snd_add]
    split_ifs <;> omega

theorem surf_eq (d : ℕ) (hd : 1 ≤ d) (p : Pos) :
    surf d p = if IsData d p then .data else if IsMeas' d p then (if XType p then .mx else .mz) else .none := by
  unfold surf
  by_cases h : IsData d p
  · simp [h]
  · simp only [h, if_false]
    by_cases h' : IsMeas' d p
    · simp [h', (isMeas_iff d hd p).mpr h']
    · have hm : ¬ IsMeas d p := fun hm => h' ((isMeas_iff d hd p).mp hm)
      simp [h', hm]

/-- Side conditions of the window lemma: the distances of `p` and `p'` to a side are equal or both exceed `R + 1`. -/
def SideMatch (R a a' : ℤ) : Prop := a = a' ∨ (R + 1 < a ∧ R + 1 < a')

/-- `p'` is a window representative of `p` (radius `R`, distances `d` and `d'`). -/
structure WinRep (R : ℤ) (d d' : ℕ) (p p' : Pos) : Prop where
  mod_x : (p'.1 - p.1) % 4 = 0
  mod_y : (p'.2 - p.2) % 4 = 0
  left : SideMatch R p.1 p'.1
  right : SideMatch R (2 * d - p.1) (2 * d' - p'.1)
  bottom : SideMatch R p.2 p'.2
  top : SideMatch R (2 * d - p.2) (2 * d' - p'.2)

/-- **Window lemma.** -/
theorem surf_window {R : ℤ} {d d' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') {p p' : Pos} (h : WinRep R d d' p p')
    (o : Pos) (ho : near (0, 0) R o) : surf d (p + o) = surf d' (p' + o) := by
  obtain ⟨hx, hy, hl, hr, hb, ht⟩ := h
  unfold SideMatch at hl hr hb ht
  unfold near at ho
  simp only at ho
  have hD : IsData d (p + o) ↔ IsData d' (p' + o) := by
    unfold IsData
    simp only [Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> omega
  have hX : XType (p + o) ↔ XType (p' + o) := by
    unfold XType
    simp only [Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> omega
  have hM : IsMeas' d (p + o) ↔ IsMeas' d' (p' + o) := by
    unfold IsMeas'
    by_cases hx : XType (p' + o)
    · have hx' : XType (p + o) := hX.mpr hx
      simp only [hx, hx', true_and, not_true_eq_false, false_and, not_false_eq_true, and_true,
        Prod.fst_add, Prod.snd_add]
      constructor <;> intro h <;> omega
    · have hx' : ¬ XType (p + o) := fun h => hx (hX.mp h)
      simp only [hx, hx', false_and, not_false_eq_true, true_and, and_true, not_true_eq_false,
        Prod.fst_add, Prod.snd_add]
      constructor <;> intro h <;> omega
  rw [surf_eq d hd, surf_eq d' hd']
  simp only [hD, hM, hX]

end QEC.Circ
