module

public import QEC.Circuit.TransferItems

@[expose] public section

/-!
# Transfer of the key lists of detectors (`keyList_transfer`)
-/

namespace QEC.Circ

theorem itemsAt_keyF_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r')
    {ρ ρ' j : ℕ} (hj : j ≤ 1) (hrj : r = ρ + j) (hrj' : r' = ρ' + j) (hρT : ρ < T) (hρT' : ρ' < T')
    (hρ0 : ρ = 0 ↔ ρ' = 0) (s : ℕ) (δ : Pos) (hδ : δ ∈ offs3) :
    (itemsAt d ρ s (m + δ)).filterMap (keyF d T B m r) = (itemsAt d' ρ' s (m' + δ)).filterMap (keyF d' T' B m' r') := by
  have hδb := mem_offs3 hδ
  have hA1 : AgreeOn (surf d) ((surf d').shift (m' - m)) (m + δ) 1 := fun p hp =>
    h.agree p (by unfold near at *; simp only [Prod.fst_add, Prod.snd_add] at *; omega)
  have hloc : locAt (surf d) ρ s (m + δ) = locAt (surf d') ρ' s (m' + δ) := by
    rw [locAt_transfer hA1 hρ0 s, show m + δ + (m' - m) = m' + δ by abel]
  simp only [itemsAt]
  rw [hloc]
  cases locAt (surf d') ρ' s (m' + δ) with
  | none => simp only [itemsOf, List.filterMap_nil]
  | some lk =>
    simp only [itemsOf]
    rw [List.filterMap_map, List.filterMap_map]
    apply filterMap_congr'
    intro o _
    simp only [Function.comp_apply]
    exact keyF_inr_transfer h hj hrj hrj' hρT hρT' s δ hδ lk o

theorem blk_keyF_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r')
    {ρ ρ' j : ℕ} (hj : j ≤ 1) (hrj : r = ρ + j) (hrj' : r' = ρ' + j) (hρT : ρ < T) (hρT' : ρ' < T')
    (hρ0 : ρ = 0 ↔ ρ' = 0) :
    (blk d ρ m).filterMap (keyF d T B m r) = (blk d' ρ' m').filterMap (keyF d' T' B m' r') := by
  unfold blk
  rw [filterMap_flatMap', filterMap_flatMap']
  apply flatMap_congr'
  intro s _
  rw [filterMap_flatMap', filterMap_flatMap']
  apply flatMap_congr'
  intro δ hδ
  exact itemsAt_keyF_transfer h hj hrj hrj' hρT hρT' hρ0 s δ hδ

theorem finPart_keyF_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r') :
    (finPart d T m r).filterMap (keyF d T B m r) = (finPart d' T' m' r').filterMap (keyF d' T' B m' r') := by
  have hr := h.hr
  have hr' := h.hr'
  have hT := h.rT
  unfold finPart
  by_cases g : r = T
  · have g' : r' = T' := by omega
    rw [if_pos g, if_pos g', List.filterMap_filterMap, List.filterMap_filterMap]
    apply filterMap_congr'
    intro δ hδ
    have hδb := mem_diag4 hδ
    have hs : surf d (m + δ) = surf d' (m' + δ) := by
      rw [h.agree _ (by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega), shift_apply]
      congr 1; abel
    by_cases hq : surf d (m + δ) = .data
    · have hq' : surf d' (m' + δ) = .data := by rw [← hs]; exact hq
      rw [if_pos hq, if_pos hq', Option.bind_some, Option.bind_some]
      exact keyF_fin_transfer h g g' δ hδ hq
    · have hq' : ¬ surf d' (m' + δ) = .data := by rw [← hs]; exact hq
      rw [if_neg hq, if_neg hq']
      simp
  · have g' : ¬ r' = T' := by omega
    rw [if_neg g, if_neg g']
    simp only [List.filterMap_nil]

/-- **Transfer of the weighted key lists of detectors.** -/
theorem keyList_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r') :
    keyList d T B m r = keyList d' T' B m' r' := by
  have hr := h.hr
  have hr' := h.hr'
  have h0 := h.r0
  have h1 := h.r1
  have hT := h.rT
  rw [keyList_eq, keyList_eq]
  unfold itemsNear
  rw [List.filterMap_append, List.filterMap_append, finPart_keyF_transfer h, filterMap_flatMap', filterMap_flatMap']
  congr 1
  unfold roundsNear
  by_cases g1 : 1 ≤ r ∧ r - 1 < T
  · have g1' : 1 ≤ r' ∧ r' - 1 < T' := by omega
    rw [if_pos g1, if_pos g1']
    have b1 := blk_keyF_transfer h (ρ := r - 1) (ρ' := r' - 1) (j := 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega)
    by_cases g2 : r < T
    · rw [if_pos g2, if_pos (hT.mp g2)]
      have b2 := blk_keyF_transfer h (ρ := r) (ρ' := r') (j := 0) (by omega) (by omega) (by omega) g2 (hT.mp g2) h0
      simp only [List.singleton_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, b1, b2]
    · rw [if_neg g2, if_neg (fun hh => g2 (hT.mpr hh))]
      simp only [List.append_nil, List.flatMap_cons, List.flatMap_nil, b1]
  · have g1' : ¬ (1 ≤ r' ∧ r' - 1 < T') := by omega
    rw [if_neg g1, if_neg g1']
    by_cases g2 : r < T
    · rw [if_pos g2, if_pos (hT.mp g2)]
      have b2 := blk_keyF_transfer h (ρ := r) (ρ' := r') (j := 0) (by omega) (by omega) (by omega) g2 (hT.mp g2) h0
      simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, b2]
    · rw [if_neg g2, if_neg (fun hh => g2 (hT.mpr hh))]
      simp only [List.append_nil, List.flatMap_nil]

end QEC.Circ
