module

public import QEC.Circuit.Instance
public import QEC.Circuit.LocalType
public import QEC.Circuit.Check

@[expose] public section

/-!
# Fault descriptors

An `Item` describes an outcome by its round, step, point, location kind and outcome index (or a final measurement
at a point). `desc` maps the abstract outcomes of `circ d T B` injectively to items; detector flips, logical effects
and weights `15 π` are functions of the item (`flips_desc`, `lgOf_desc`, `pi_desc`).

`itemsNear d T m r` lists the items of the outcomes that can change `D_{m,r}`: in-round outcomes at points within
ℓ∞-distance 3 of `m` in rounds `r - 1` and `r`, and the final measurements of the data neighbours of `m` if `r = T`.
-/

namespace QEC.Circ

open Finset

/-- Fault descriptors. -/
inductive Item where
  | inr (ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ)
  | fin (q : Pos)
  deriving DecidableEq

/-- Detector flips of an item. -/
def flipsI (d T : ℕ) (B : Basis) : Item → Pos → ℕ → Bool
  | .inr ρ s c lk o, m, r => detFlipIn (surf d) B T ρ s c lk o m r
  | .fin q, m, r => detFlipFin (surf d) T q m r

/-- Logical effect of an item. -/
def lgI (d T : ℕ) (B : Basis) : Item → Bool
  | .inr ρ s c lk o => logFlipIn d B T ρ s c lk o
  | .fin q => logFlipFin d B q

/-- The weight `15 π` of an item. -/
def wI : Item → ℕ
  | .inr _ _ _ lk _ => wt15 lk
  | .fin _ => 15

/-- The descriptor of an abstract outcome. -/
def desc {d T : ℕ} : (Σ ℓ : Loc d T, Out ℓ) → Item
  | ⟨.inl x, o⟩ => .inr x.1.1 x.1.2.1 x.1.2.2.pos (Loc.kind (.inl x)) o
  | ⟨.inr q, _⟩ => .fin q.1.pos

theorem flips_desc {d T : ℕ} (B : Basis) (f : Σ ℓ : Loc d T, Out ℓ) (v : Det d T B) :
    flips B f.1 f.2 v = flipsI d T B (desc f) v.1.1.pos v.1.2 := by
  obtain ⟨ℓ, o⟩ := f
  cases ℓ <;> rfl

theorem lgOf_desc {d T : ℕ} (B : Basis) (f : Σ ℓ : Loc d T, Out ℓ) :
    lgOf B f.1 f.2 = lgI d T B (desc f) := by
  obtain ⟨ℓ, o⟩ := f
  cases ℓ <;> rfl

theorem wt15_nOut (lk : LocKind) : (wt15 lk : ℝ) = 15 * (1 / (lk.nOut : ℝ)) := by
  cases lk <;> norm_num [wt15, LocKind.nOut]

theorem pi_desc {d T : ℕ} (B : Basis) (f : Σ ℓ : Loc d T, Out ℓ) :
    15 * (circ d T B).π f.1 f.2 = (wI (desc f) : ℝ) := by
  obtain ⟨ℓ, o⟩ := f
  cases ℓ with
  | inl x => simp only [circ, desc, wI]; rw [wt15_nOut]
  | inr q => simp [circ, desc, wI, Loc.kind, LocKind.nOut]

theorem Pt.pos_inj {d : ℕ} {p q : Pt d} (h : p.pos = q.pos) : p = q := by
  simp only [Pt.pos, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem desc_inj {d T : ℕ} : Function.Injective (desc (d := d) (T := T)) := by
  rintro ⟨ℓ₁, o₁⟩ ⟨ℓ₂, o₂⟩ h
  cases ℓ₁ with
  | inl x₁ =>
    cases ℓ₂ with
    | inl x₂ =>
      simp only [desc, Item.inr.injEq] at h
      obtain ⟨h1, h2, h3, -, h5⟩ := h
      have hx : x₁ = x₂ := by
        apply Subtype.ext
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Pt.pos_inj h3))
      subst hx
      have : o₁ = o₂ := Fin.ext h5
      subst this
      rfl
    | inr _ => simp [desc] at h
  | inr q₁ =>
    cases ℓ₂ with
    | inl _ => simp [desc] at h
    | inr q₂ =>
      simp only [desc, Item.fin.injEq] at h
      have hq : q₁ = q₂ := Subtype.ext (Pt.pos_inj h)
      subst hq
      have : o₁ = o₂ := Fin.ext (by have := o₁.2; have := o₂.2; simp [Loc.kind, LocKind.nOut] at *; omega)
      subst this
      rfl

/-- Rounds whose outcomes can change layer `r`. -/
def roundsNear (T r : ℕ) : List ℕ :=
  (if 1 ≤ r ∧ r - 1 < T then [r - 1] else []) ++ (if r < T then [r] else [])

/-- The items of a location (none if there is no location). -/
def itemsOf (ρ s : ℕ) (c : Pos) : Option LocKind → List Item
  | none => []
  | some lk => (List.range lk.nOut).map (fun o => .inr ρ s c lk o)

/-- The items of the in-round outcomes at `c`, step `s`, round `ρ`. -/
def itemsAt (d : ℕ) (ρ s : ℕ) (c : Pos) : List Item := itemsOf ρ s c (locAt (surf d) ρ s c)

/-- The diagonal offsets. -/
def diag4 : List Pos := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- The items of the in-round outcomes of round `ρ` at points within distance 3 of `m`. -/
def blk (d ρ : ℕ) (m : Pos) : List Item :=
  (List.range 8).flatMap fun s => offs3.flatMap fun δ => itemsAt d ρ s (m + δ)

/-- The items of the final measurements of the data neighbours of `m` (if `r = T`). -/
def finPart (d T : ℕ) (m : Pos) (r : ℕ) : List Item :=
  if r = T then diag4.filterMap (fun δ => if surf d (m + δ) = .data then some (Item.fin (m + δ)) else none)
  else []

/-- The items of the outcomes that can change `D_{m,r}`. -/
def itemsNear (d T : ℕ) (m : Pos) (r : ℕ) : List Item :=
  ((roundsNear T r).flatMap fun ρ => blk d ρ m) ++ finPart d T m r

theorem offs3_nodup : offs3.Nodup := by decide

theorem diag4_nodup : diag4.Nodup := by decide

theorem roundsNear_nodup (T r : ℕ) : (roundsNear T r).Nodup := by
  unfold roundsNear
  split_ifs <;> simp <;> omega

theorem itemsAt_nodup (d ρ s : ℕ) (c : Pos) : (itemsAt d ρ s c).Nodup := by
  unfold itemsAt
  cases locAt (surf d) ρ s c with
  | none => exact List.nodup_nil
  | some lk =>
    apply List.Nodup.map _ (List.nodup_range)
    intro a b h
    simp only [Item.inr.injEq] at h
    exact h.2.2.2.2

theorem mem_itemsAt {d ρ s : ℕ} {c : Pos} {it : Item} :
    it ∈ itemsAt d ρ s c ↔ ∃ lk o, locAt (surf d) ρ s c = some lk ∧ o < lk.nOut ∧ it = .inr ρ s c lk o := by
  unfold itemsAt
  cases locAt (surf d) ρ s c with
  | none => simp [itemsOf]
  | some lk =>
    simp only [itemsOf, List.mem_map, List.mem_range, Option.some.injEq]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨lk, o, rfl, ho, rfl⟩
    · rintro ⟨lk', o, rfl, ho, rfl⟩
      exact ⟨o, ho, rfl⟩

theorem itemsNear_nodup (d T : ℕ) (m : Pos) (r : ℕ) : (itemsNear d T m r).Nodup := by
  unfold itemsNear blk finPart
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun ρ _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun s _ => ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun δ _ => itemsAt_nodup _ _ _ _, ?_⟩
        apply List.Pairwise.imp _ offs3_nodup
        intro a b hab
        simp only [Function.onFun]
        rw [List.disjoint_left]
        intro it h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := mem_itemsAt.mp h1
        obtain ⟨_, _, _, _, h⟩ := mem_itemsAt.mp h2
        simp only [Item.inr.injEq] at h
        exact hab (add_left_cancel h.2.2.1)
      · apply List.Pairwise.imp _ (List.nodup_range)
        intro a b hab
        simp only [Function.onFun]
        rw [List.disjoint_left]
        intro it h1 h2
        simp only [List.mem_flatMap] at h1 h2
        obtain ⟨_, _, h1⟩ := h1
        obtain ⟨_, _, h2⟩ := h2
        obtain ⟨_, _, _, _, rfl⟩ := mem_itemsAt.mp h1
        obtain ⟨_, _, _, _, h⟩ := mem_itemsAt.mp h2
        simp only [Item.inr.injEq] at h
        exact hab h.2.1
    · apply List.Pairwise.imp _ (roundsNear_nodup T r)
      intro a b hab
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro it h1 h2
      simp only [List.mem_flatMap] at h1 h2
      obtain ⟨_, _, _, _, h1⟩ := h1
      obtain ⟨_, _, _, _, h2⟩ := h2
      obtain ⟨_, _, _, _, rfl⟩ := mem_itemsAt.mp h1
      obtain ⟨_, _, _, _, h⟩ := mem_itemsAt.mp h2
      simp only [Item.inr.injEq] at h
      exact hab h.1
  · split_ifs
    · apply List.Nodup.filterMap _ diag4_nodup
      intro a b it ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha hb with h1 h2 <;> simp only [Option.some.injEq, reduceCtorEq] at ha hb
      rw [← ha, Item.fin.injEq] at hb
      exact (add_left_cancel hb).symm
    · exact List.nodup_nil
  · intro a ha b hb hab
    subst hab
    split_ifs at hb
    · simp only [List.mem_filterMap] at hb
      obtain ⟨δ, _, hδ⟩ := hb
      split_ifs at hδ
      simp only [List.mem_flatMap] at ha
      obtain ⟨_, _, _, _, _, _, ha⟩ := ha
      obtain ⟨_, _, _, _, rfl⟩ := mem_itemsAt.mp ha
      simp at hδ
    · simp at hb

end QEC.Circ
