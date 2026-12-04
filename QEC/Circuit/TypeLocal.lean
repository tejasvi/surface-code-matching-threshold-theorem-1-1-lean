module

public import QEC.Circuit.Items
public import QEC.Circuit.Group

@[expose] public section

/-!
# Detector types from the items near the detector

`keyI d T B m r it` is the key of an item for the detector `D_{m,r}`: the other changed detectors found in the
window of the item (relative to `(m, r)`), and the logical effect. If every outcome `f` hitting `v` has its item in
`itemsNear` and key `encV v (other f)` (an injective code of the other end of its edge), the multiset of the
coefficients `15 c_e` at `v` is the multiset of the grouped weights of the item list (`typeMult_eq`).
-/

namespace QEC.Circ

open Finset

/-- The other changed detectors of an item, relative to `(m, r)`, in the window of the item. -/
def othersI (d T : ℕ) (B : Basis) (m : Pos) (r : ℕ) : Item → List (Pos × ℤ)
  | it@(.inr ρ _ c _ _) => offs3.flatMap fun δ => [0, 1].filterMap fun j =>
      if flipsI d T B it (c + δ) (ρ + j) = true ∧ surf d (c + δ) = B.sec ∧ ¬ (c + δ = m ∧ ρ + j = r)
      then some (c + δ - m, ((ρ + j : ℕ) : ℤ) - r) else none
  | it@(.fin q) => diag4.filterMap fun δ =>
      if flipsI d T B it (q + δ) T = true ∧ surf d (q + δ) = B.sec ∧ ¬ (q + δ = m ∧ T = r)
      then some (q + δ - m, (T : ℤ) - r) else none

/-- The key of an item for `D_{m,r}`. -/
def keyI (d T : ℕ) (B : Basis) (m : Pos) (r : ℕ) (it : Item) : List (Pos × ℤ) × Bool :=
  (othersI d T B m r it, lgI d T B it)

/-- The weighted keys of the items near `D_{m,r}` that change it. -/
def keyList (d T : ℕ) (B : Basis) (m : Pos) (r : ℕ) : List ((List (Pos × ℤ) × Bool) × ℕ) :=
  (itemsNear d T m r).filterMap fun it =>
    if flipsI d T B it m r = true then some (keyI d T B m r it, wI it) else none

/-- The relative position of a detector. -/
def relDet {d T : ℕ} {B : Basis} (m : Pos) (r : ℕ) (u : Det d T B) : Pos × ℤ :=
  (u.1.1.pos - m, ((u.1.2 : ℕ) : ℤ) - r)

/-- Code of the other end of an edge at `v`. -/
def encV {d T : ℕ} {B : Basis} (m : Pos) (r : ℕ) : Vx (Det d T B) → List (Pos × ℤ) × Bool
  | .det u => ([relDet m r u], false)
  | .b1 => ([], true)
  | .b2 => ([], false)

theorem relDet_inj {d T : ℕ} {B : Basis} (m : Pos) (r : ℕ) {u w : Det d T B} (h : relDet m r u = relDet m r w) :
    u = w := by
  simp only [relDet, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at h
  apply Subtype.ext
  exact Prod.ext (Pt.pos_inj h.1) (Fin.ext h.2)

theorem encV_inj {d T : ℕ} {B : Basis} (m : Pos) (r : ℕ) : Function.Injective (encV (d := d) (T := T) (B := B) m r) := by
  intro x y h
  cases x <;> cases y <;> simp_all [encV, relDet_inj m r]
  exact relDet_inj m r h

/-! ## Grouping along a partition -/

theorem group_partition {α β K : Type*} [DecidableEq β] [DecidableEq K] (S : Finset α) (key : α → K)
    (other : α → β) (h : ∀ a ∈ S, ∀ b ∈ S, other a = other b ↔ key a = key b) (w : α → ℕ) (g : ℕ → ℝ) :
    (S.image other).val.map (fun y => g (∑ a ∈ S.filter (fun a => other a = y), w a)) =
      (S.image key).val.map (fun k => g (∑ a ∈ S.filter (fun a => key a = k), w a)) := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨a₀, ha₀⟩
  · subst hS; simp
  let ψ : K → β := fun k => if hk : ∃ a ∈ S, key a = k then other (Classical.choose hk) else other a₀
  have hψ : ∀ a ∈ S, ψ (key a) = other a := by
    intro a ha
    have hk : ∃ a' ∈ S, key a' = key a := ⟨a, ha, rfl⟩
    simp only [ψ, dif_pos hk]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hk
    exact (h _ h1 a ha).mpr h2
  have himg : S.image other = (S.image key).image ψ := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨key a, ⟨a, ha, rfl⟩, hψ a ha⟩
    · rintro ⟨k, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, (hψ a ha).symm⟩
  have hinj : Set.InjOn ψ ↑(S.image key) := by
    intro k₁ hk₁ k₂ hk₂ he
    simp only [coe_image, Set.mem_image, mem_coe] at hk₁ hk₂
    obtain ⟨a₁, ha₁, rfl⟩ := hk₁
    obtain ⟨a₂, ha₂, rfl⟩ := hk₂
    rw [hψ a₁ ha₁, hψ a₂ ha₂] at he
    exact (h _ ha₁ _ ha₂).mp he
  rw [himg, Finset.image_val_of_injOn hinj, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro k hk
  simp only [Function.comp]
  obtain ⟨a₁, ha₁, rfl⟩ : ∃ a ∈ S, key a = k := by simpa using hk
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, he⟩
    exact ⟨ha, (h _ ha _ ha₁).mp (he.trans (hψ a₁ ha₁))⟩
  · rintro ⟨ha, he⟩
    exact ⟨ha, ((h _ ha _ ha₁).mpr he).trans (hψ a₁ ha₁).symm⟩

/-! ## Items near a detector are items of abstract outcomes -/

theorem surf_box {d : ℕ} {c : Pos} (h : surf d c ≠ .none) :
    0 ≤ c.1 ∧ c.1 ≤ 2 * (d : ℤ) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 * (d : ℤ) := by
  unfold surf at h
  split_ifs at h with h1 h2
  · unfold IsData at h1; omega
  · unfold IsMeas at h2; omega
  · unfold IsMeas at h2; omega
  · exact absurd rfl h

theorem locAt_some_kind {L : Layout} {ρ s : ℕ} {c : Pos} {lk : LocKind} (h : locAt L ρ s c = some lk) :
    L c ≠ .none := by
  intro hc
  unfold locAt at h
  simp [hc] at h

/-- The box point of a lattice point in the box. -/
def toPt (d : ℕ) (c : Pos) (h : 0 ≤ c.1 ∧ c.1 ≤ 2 * (d : ℤ) ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 * (d : ℤ)) : Pt d :=
  (⟨c.1.toNat, by omega⟩, ⟨c.2.toNat, by omega⟩)

theorem toPt_pos (d : ℕ) (c : Pos) (h) : (toPt d c h).pos = c := by
  unfold toPt Pt.pos
  ext <;> simp <;> omega

theorem mem_roundsNear {T r ρ : ℕ} (h : ρ ∈ roundsNear T r) : ρ < T ∧ (ρ = r - 1 ∧ 1 ≤ r ∨ ρ = r) := by
  unfold roundsNear at h
  split_ifs at h <;> simp at h <;> omega

theorem exists_desc {d T : ℕ} {m : Pos} {r : ℕ} {it : Item} (h : it ∈ itemsNear d T m r) :
    ∃ f : Σ ℓ : Loc d T, Out ℓ, desc f = it := by
  unfold itemsNear blk finPart at h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_flatMap, List.mem_range] at h
    obtain ⟨ρ, hρ, s, hs, δ, -, hit⟩ := h
    obtain ⟨lk, o, hloc, ho, rfl⟩ := mem_itemsAt.mp hit
    have hb := surf_box (locAt_some_kind hloc)
    have hρT := (mem_roundsNear hρ).1
    let x : InLoc d T := ⟨(⟨ρ, hρT⟩, ⟨s, hs⟩, toPt d (m + δ) hb), by
      simp only [toPt_pos]; rw [hloc]; rfl⟩
    have hk : Loc.kind (.inl x : Loc d T) = lk := by
      simp only [Loc.kind, x, toPt_pos]
      simp [hloc]
    refine ⟨⟨.inl x, ⟨o, by rw [hk]; exact ho⟩⟩, ?_⟩
    simp only [desc, x, toPt_pos, hk]
  · split_ifs at h with hr
    · simp only [List.mem_filterMap] at h
      obtain ⟨δ, -, hδ⟩ := h
      split_ifs at hδ with hq
      simp only [Option.some.injEq] at hδ
      subst hδ
      have hb := surf_box (d := d) (c := m + δ) (by rw [hq]; decide)
      let q : FinLoc d := ⟨toPt d (m + δ) hb, by rw [toPt_pos]; exact hq⟩
      refine ⟨⟨.inr q, ⟨0, by simp [Loc.kind, LocKind.nOut]⟩⟩, ?_⟩
      simp only [desc, q, toPt_pos]
    · simp at h

theorem filterMap_ite_eq {α β : Type*} (p : α → Bool) (F : α → β) :
    ∀ l : List α, l.filterMap (fun x => if p x = true then some (F x) else none) = (l.filter p).map F
  | [] => rfl
  | x :: l => by
    by_cases h : p x = true
    · simp [List.filterMap_cons, List.filter_cons, h, filterMap_ite_eq p F l]
    · simp [List.filterMap_cons, List.filter_cons, h, filterMap_ite_eq p F l]

/-- **Detector types from the items near the detector.** -/
theorem typeMult_eq (d T : ℕ) (B : Basis) (v : Det d T B) (hE : EdgeEnc (circ d T B))
    (hloc : ∀ f : Σ ℓ : Loc d T, Out ℓ, v ∈ (circ d T B).sig f.1 f.2 → desc f ∈ itemsNear d T v.1.1.pos v.1.2)
    (hkey : ∀ f : Σ ℓ : Loc d T, Out ℓ, v ∈ (circ d T B).sig f.1 f.2 →
      keyI d T B v.1.1.pos v.1.2 (desc f) = encV v.1.1.pos v.1.2 ((circ d T B).other v f)) :
    (univ.filter ((circ d T B).G.Adj (Vx.det v))).val.map (fun y => 15 * (circ d T B).c s(Vx.det v, y)) =
      (((groupList (keyList d T B v.1.1.pos v.1.2)).map Prod.snd : List ℕ) : Multiset ℕ).map
        (fun n : ℕ => (n : ℝ)) := by
  classical
  set m := v.1.1.pos with hm
  set r : ℕ := (v.1.2 : ℕ) with hr
  set Cc := circ d T B with hCc
  have hhit : ∀ f : Σ ℓ : Loc d T, Out ℓ, v ∈ Cc.sig f.1 f.2 ↔ flipsI d T B (desc f) m r = true := by
    intro f
    show v ∈ sigOf B f.1 f.2 ↔ _
    rw [sigOf, Finset.mem_filter, flips_desc]
    simp only [Finset.mem_univ, true_and]
    exact Iff.rfl
  set N : Finset (Σ ℓ : Loc d T, Out ℓ) := univ.filter (fun f => desc f ∈ itemsNear d T m r) with hN
  have h1 := Cc.types_mult_eq_of_subset hE v (fun x => 15 * x) N (fun f hf => by simp [N, hloc f hf])
  rw [h1]
  set S := N.filter (fun f => v ∈ Cc.sig f.1 f.2) with hS
  have hw : ∀ y, 15 * ∑ f ∈ S.filter (fun f => Cc.other v f = y), Cc.π f.1 f.2 =
      ((∑ f ∈ S.filter (fun f => Cc.other v f = y), wI (desc f) : ℕ) : ℝ) := by
    intro y
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun f _ => pi_desc B f)
  simp only [hw]
  have hpart : ∀ a ∈ S, ∀ b ∈ S, Cc.other v a = Cc.other v b ↔
      keyI d T B m r (desc a) = keyI d T B m r (desc b) := by
    intro a ha b hb
    have ha' : v ∈ Cc.sig a.1 a.2 := (Finset.mem_filter.mp ha).2
    have hb' : v ∈ Cc.sig b.1 b.2 := (Finset.mem_filter.mp hb).2
    rw [hkey a ha', hkey b hb']
    exact ⟨fun h => h ▸ rfl, fun h => encV_inj m r h⟩
  rw [group_partition S (fun f => keyI d T B m r (desc f)) (Cc.other v) hpart (fun f => wI (desc f))
    (fun n => (n : ℝ))]
  -- the item list as a multiset
  have hl : ((keyList d T B m r : List _) : Multiset _) =
      S.val.map (fun f => (keyI d T B m r (desc f), wI (desc f))) := by
    unfold keyList
    rw [filterMap_ite_eq (fun it => flipsI d T B it m r) (fun it => (keyI d T B m r it, wI it))]
    have himg : S.image desc = ((itemsNear d T m r).filter (fun it => flipsI d T B it m r)).toFinset := by
      ext it
      simp only [mem_image, List.mem_toFinset, List.mem_filter]
      constructor
      · rintro ⟨f, hf, rfl⟩
        simp only [hS, hN, mem_filter, mem_univ, true_and] at hf
        exact ⟨hf.1, (hhit f).mp hf.2⟩
      · rintro ⟨hmem, hfl⟩
        obtain ⟨f, rfl⟩ := exists_desc hmem
        refine ⟨f, ?_, rfl⟩
        simp only [hS, hN, mem_filter, mem_univ, true_and]
        exact ⟨hmem, (hhit f).mpr hfl⟩
    have hnd : ((itemsNear d T m r).filter (fun it => flipsI d T B it m r)).Nodup :=
      (itemsNear_nodup d T m r).filter _
    have hval : (S.image desc).val = S.val.map desc :=
      Finset.image_val_of_injOn (fun a _ b _ h => desc_inj h)
    rw [← Multiset.map_coe, himg] at *
    rw [List.toFinset_val, List.dedup_eq_self.mpr hnd] at hval
    rw [hval, Multiset.map_map]
    rfl
  have hg := groupList_weights (keyList d T B m r)
  rw [hg, Multiset.map_map]
  have hset : ((keyList d T B m r).map Prod.fst).toFinset = S.image (fun f => keyI d T B m r (desc f)) := by
    ext k
    simp only [List.mem_toFinset, mem_image]
    rw [← Multiset.mem_coe, ← Multiset.map_coe, hl, Multiset.map_map]
    simp
  rw [hset]
  apply Multiset.map_congr rfl
  intro k _
  simp only [Function.comp]
  rw [sumFor_of_finset S (fun f => keyI d T B m r (desc f)) (fun f => wI (desc f)) _ hl k]

end QEC.Circ
