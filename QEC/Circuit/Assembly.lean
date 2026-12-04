module

public import QEC.Circuit.Reps

@[expose] public section

/-!
# Assembly: the per-outcome facts and the detector types for all odd `d ≥ 3`, `T ≥ 1`

`RepChecks B` collects the computational checks on the representative instances `d' ∈ {3,5,7,9,13}`. From it,
every outcome of `circ d T B` satisfies `faultOK` (`faultOK_all`) and every detector has one of the node types
(`types_all`).
-/

namespace QEC.Circ

/-- The literal masks of the representative instances. -/
def litOf : ℕ → Masks
  | 3 => lit3
  | 5 => lit5
  | 7 => lit7
  | 9 => lit9
  | _ => lit13

theorem litOf_eq (d : ℕ) (hd : d ∈ [3, 5, 7, 9, 13]) : litOf d = masksOf (surf d) (2 * d + 3) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact lit3_eq
  · exact lit5_eq
  · exact lit7_eq
  · exact lit9_eq
  · exact lit13_eq

/-- The layer classes `(T', r')` of the type checks. -/
def classes : List (ℕ × ℕ) := [(1, 0), (2, 1), (1, 1), (3, 2), (2, 2)]

theorem repLay_mem (T r : ℕ) : repLay T r ∈ classes := by
  unfold repLay classes; split_ifs <;> simp

/-- **The computational checks on the representative instances.** -/
structure RepChecks (B : Basis) : Prop where
  fault : ∀ d ∈ [3, 5, 7, 9, 13], ∀ it ∈ allItems d (litOf d).layout, fastFaultOK (fi d B (litOf d)) 2 it = true
  types : ∀ d ∈ [3, 5, 7, 9, 13], ∀ m ∈ secPos d B (litOf d).layout, ∀ x ∈ classes,
    fastTypeOK (fi d B (litOf d)) x.1 m x.2 = true

theorem layout_litOf (d : ℕ) (hd : d ∈ [3, 5, 7, 9, 13]) : (litOf d).layout = surf d := by
  rw [litOf_eq d hd]; exact layout_masksOf _ _ (suppBox_surf d)

theorem mem_castRange {n : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < n) :
    x ∈ (do let a ← List.range n; pure (a : ℤ) : List ℤ) := by
  simp
  exact ⟨x.toNat, by omega, by omega⟩

theorem itemOK_inr {d T ρ s : ℕ} {c : Pos} {lk : LocKind} {o : ℕ} (h1 : ρ < T) (h2 : s ≤ 7)
    (h3 : inner (2 * d + 3) c) : ItemOK d T (.inr ρ s c lk o) := by
  simp only [ItemOK]; exact ⟨h1, h2, h3⟩

theorem itemOK_fin {d T : ℕ} {q : Pos} (h : inBox (2 * d + 3) q) : ItemOK d T (.fin q) := by
  simp only [ItemOK]; exact h

theorem mem_allItems_inr {d : ℕ} {L : Layout} {ρ s : ℕ} {c : Pos} {lk : LocKind} {o : ℕ} (hρ : ρ < 2) (hs : s < 8)
    (hc : 0 ≤ c.1 ∧ c.1 ≤ 2 * d ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 * d) (hloc : locAt L ρ s c = some lk) (ho : o < lk.nOut) :
    Item.inr ρ s c lk o ∈ allItems d L := by
  unfold allItems stepItems
  apply List.mem_append_left
  simp only [List.mem_flatMap]
  refine ⟨ρ, List.mem_range.mpr hρ, s, List.mem_range.mpr hs, c.1, mem_castRange hc.1 (by omega), c.2,
    mem_castRange hc.2.2.1 (by omega), ?_⟩
  unfold itemsAtL
  rw [show ((c.1, c.2) : Pos) = c from rfl, hloc]
  simp only [itemsOf, List.mem_map, List.mem_range]
  exact ⟨o, ho, rfl⟩

theorem mem_allItems_fin {d : ℕ} {L : Layout} {q : Pos} (hq : 0 ≤ q.1 ∧ q.1 ≤ 2 * d ∧ 0 ≤ q.2 ∧ q.2 ≤ 2 * d)
    (hd : L q = .data) : Item.fin q ∈ allItems d L := by
  unfold allItems finItems
  apply List.mem_append_right
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨q.1, mem_castRange hq.1 (by omega), q.2, mem_castRange hq.2.2.1 (by omega), ?_⟩
  rw [show ((q.1, q.2) : Pos) = q from rfl, if_pos hd]

/-- **Every outcome satisfies the per-outcome facts.** -/
theorem faultOK_all {B : Basis} (hR : RepChecks B) {d T : ℕ} (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T)
    (f : Σ ℓ : Loc d T, Out ℓ) : faultOK d T B (desc f) := by
  have hmem := repD_mem d hd3 hd
  set d' := repD d with hd'
  have hd'1 : 1 ≤ d' := repD_ge d (by omega)
  have hL := layout_litOf d' hmem
  have hM := litOf_eq d' hmem
  cases hf : desc f with
  | inr ρ s c lk o =>
    obtain ⟨hρ, hs, hloc, ho⟩ := desc_inr_valid f hf
    have hc := surf_box (locAt_some_kind hloc)
    have hFM := faultMatch_rep B hd3 hd hT hc hρ
    have hρ0 : ρ = 0 ↔ min ρ 1 = 0 := by omega
    have hloc' : locAt (surf d') (min ρ 1) s (repP d c) = some lk := by
      have := locAt_transfer (L := surf d) (L' := surf d') (τ := repP d c - c) (c := c)
        (hFM.agree.mono (by norm_num)) hρ0 s
      rw [show c + (repP d c - c) = repP d c by abel] at this
      rw [← this]; exact hloc
    have hc' := surf_box (locAt_some_kind hloc')
    have hmemI : Item.inr (min ρ 1) s (repP d c) lk o ∈ allItems d' (litOf d').layout := by
      rw [hL]; exact mem_allItems_inr (by omega) hs hc' hloc' ho
    have hfast := hR.fault d' hmem _ hmemI
    have hok' := faultOK_of_fast hM (by norm_num) _
      (itemOK_inr (by omega) (by omega) (inner_of_qubit (locAt_some_kind hloc'))) hfast
    exact (faultOK_inr_transfer hFM s lk o).mpr hok'
  | fin q =>
    have hq := desc_fin_valid f hf
    have hqb := surf_box (d := d) (c := q) (by rw [hq]; decide)
    have hFM := faultMatch_rep B hd3 hd hT hqb (ρ := 0) (by omega)
    have hq' : surf d' (repP d q) = .data := by
      have := hFM.agree q (by unfold near; omega)
      rw [shift_apply, show q + (repP d q - q) = repP d q by abel] at this
      rw [← this]; exact hq
    have hqb' := surf_box (d := d') (c := repP d q) (by rw [hq']; decide)
    have hmemI : Item.fin (repP d q) ∈ allItems d' (litOf d').layout := by
      rw [hL]; exact mem_allItems_fin hqb' hq'
    have hfast := hR.fault d' hmem _ hmemI
    have hok' := faultOK_of_fast hM (by norm_num) _
      (itemOK_fin (inner_inBox (inner_of_qubit (by rw [hq']; decide)))) hfast
    exact (faultOK_fin_transfer hFM hq).mpr hok'

theorem insDesc_perm (a : ℕ) : ∀ l : List ℕ, (insDesc a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold insDesc
    split_ifs
    · exact List.Perm.refl _
    · exact ((insDesc_perm a l).cons b).trans (List.Perm.swap a b l)

theorem foldl_insDesc_perm : ∀ (l acc : List ℕ), (l.foldl (fun acc a => insDesc a acc) acc).Perm (l ++ acc)
  | [], acc => List.Perm.refl _
  | a :: l, acc => by
    rw [List.foldl_cons]
    refine (foldl_insDesc_perm l _).trans ?_
    refine ((List.Perm.refl l).append (insDesc_perm a acc)).trans ?_
    exact List.perm_middle

theorem sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  have := foldl_insDesc_perm l []
  rw [List.append_nil] at this
  exact this

theorem mem_secPos {d : ℕ} {B : Basis} {L : Layout} {m : Pos} (hm : 0 ≤ m.1 ∧ m.1 ≤ 2 * d ∧ 0 ≤ m.2 ∧ m.2 ≤ 2 * d)
    (hs : L m = B.sec) : m ∈ secPos d B L := by
  unfold secPos
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨m.1, mem_castRange hm.1 (by omega), m.2, mem_castRange hm.2.2.1 (by omega), ?_⟩
  rw [show ((m.1, m.2) : Pos) = m from rfl, if_pos hs]

/-- **Every detector has one of the node types** (as a multiset of `15 c_e`, through `keyList`). -/
theorem types_all {B : Basis} (hR : RepChecks B) {d T : ℕ} (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T)
    (v : Det d T B) : ∃ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX,
      (((groupList (keyList d T B v.pos v.lay)).map Prod.snd : List ℕ) : Multiset ℕ) =
        ((t.map Prod.fst : List ℕ) : Multiset ℕ) := by
  have hmem := repD_mem d hd3 hd
  set d' := repD d with hd'
  have hL := layout_litOf d' hmem
  have hM := litOf_eq d' hmem
  have DM := detMatch_rep B hd3 hd hT v.sec v.lay_le
  have hm' : surf d' (repP d v.pos) = B.sec := by
    have := DM.agree v.pos (by unfold near; omega)
    rw [shift_apply, show v.pos + (repP d v.pos - v.pos) = repP d v.pos by abel] at this
    rw [← this]; exact v.sec
  have hb' := surf_box (d := d') (c := repP d v.pos) (by rw [hm']; cases B <;> decide)
  have hcls := repLay_mem T v.lay
  have hT' : 1 ≤ (repLay T v.lay).1 := by unfold repLay; split_ifs <;> simp
  have hfast := hR.types d' hmem (repP d v.pos) (by rw [hL]; exact mem_secPos hb' hm') _ hcls
  rw [keyList_transfer DM, ← fastKeyList_eq hM hT' _ hm' _ DM.hr']
  unfold fastTypeOK at hfast
  obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hfast
  refine ⟨t, ht, ?_⟩
  have heq' := beq_iff_eq.mp heq
  rw [heq']
  exact (Multiset.coe_eq_coe.mpr (sortDesc_perm _)).symm

end QEC.Circ
