module

public import QEC.Circuit.FastCheck
public import QEC.Circuit.FastCorrect
public import QEC.Circuit.LitFacts

@[expose] public section

/-!
# Correctness of the final computable checks

For the instance `fi d B M` with `M = masksOf (surf d) (2d+3)`: the mask bits of an item are its detector changes
(`layBit_inr`, `layBit_fin`), its fast logical effect is `lgI` (`fastLgX_eq`), hence `fastFaultOK` implies
`faultOK` (`faultOK_of_fast`) and `fastKeyList = keyList` (`fastKeyList_eq`).
-/

namespace QEC.Circ

variable {d : ℕ} {B : Basis} {M : Masks}

theorem surf_none_of_not_inBox {d : ℕ} {p : Pos} (h : ¬ inBox (2 * d + 3) p) : surf d p = .none :=
  suppBox_surf d p (fun hi => h (inner_inBox hi))

theorem inner_of_sec {d : ℕ} {B : Basis} {p : Pos} (h : surf d p = B.sec) : inner (2 * d + 3) p := by
  by_contra hn
  have := suppBox_surf d p hn
  rw [this] at h
  cases B <;> simp [Basis.sec] at h

theorem msec_testBit (hM : M = masksOf (surf d) (2 * d + 3)) (p : Pos) (hp : inBox (2 * d + 3) p) :
    (fi d B M).msec.testBit (idx (2 * d + 3) p) = decide (surf d p = B.sec) := by
  rw [msec_eq d B M hM, testBit_kmask _ _ _ p hp]

/-- The layer bits of an in-round item are its detector changes at sector points. -/
theorem layBit_inr (hM : M = masksOf (surf d) (2 * d + 3)) {T ρ s : ℕ} (hρ : ρ < T) (hs : s ≤ 7) {c : Pos}
    (hc : inner (2 * d + 3) c) (lk : LocKind) (o : ℕ) (j : ℕ) (hj : j ≤ 1) (p : Pos) :
    layBit (fi d B M) (outF (fi d B M) s c lk o) j p =
      (decide (surf d p = B.sec) && flipsI d T B (.inr ρ s c lk o) p (ρ + j)) := by
  have hW : (fi d B M).M.W = 2 * d + 3 := by subst hM; rfl
  have hO := outF_eq d B M hM s hs c lk o
  unfold layBit
  rw [hW]
  by_cases hb : inBox (2 * d + 3) p
  · by_cases hsec : surf d p = B.sec
    · have hin := inner_of_sec hsec
      have hcor := outSig_correct (surf d) (2 * d + 3) (suppBox_surf d) B ρ s c hc lk o p hin hsec
      simp only [hb, decide_true, Bool.true_and, hsec]
      simp only [flipsI]
      rw [detFlipIn_eq (surf d) B T ρ s hρ c lk o p hsec (ρ + j) (by omega)]
      dsimp only
      rcases Nat.lt_or_ge j 1 with h0 | h1
      · have hj0 : j = 0 := by omega
        subst hj0
        simp only [if_true, add_zero]
        rw [hO.1, hcor.1]
      · have hj1 : j = 1 := by omega
        subst hj1
        simp only [show (1 : ℕ) ≠ 0 by decide, if_false, show ρ + 1 ≠ ρ by omega, if_true]
        rw [hO.2, hcor.2]
    · have hx : ∀ y : ℕ, (y &&& (fi d B M).msec).testBit (idx (2 * d + 3) p) = false := by
        intro y
        rw [Nat.testBit_and, msec_testBit hM p hb]
        simp [hsec]
      simp only [hb, decide_true, Bool.true_and, hsec, decide_false, Bool.false_and]
      split_ifs
      · simp only [outF]; exact hx _
      · simp only [outF, Nat.testBit_xor]; rw [hx, hx]; rfl
  · have hs' : ¬ surf d p = B.sec := by rw [surf_none_of_not_inBox hb]; cases B <;> decide
    simp [hb, hs']

/-- The layer bits of a final measurement error are its detector changes at sector points. -/
theorem layBit_fin (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) {q : Pos}
    (hq : inBox (2 * d + 3) q) (p : Pos) :
    layBit (fi d B M) (itemMasks (fi d B M) (.fin q)) 1 p =
      (decide (surf d p = B.sec) && flipsI d T B (.fin q) p T) := by
  have hW : (fi d B M).M.W = 2 * d + 3 := by subst hM; rfl
  have hMd : (fi d B M).M = masksOf (surf d) (2 * d + 3) := hM
  unfold layBit itemMasks finMask
  rw [hW]
  simp only [show (1 : ℕ) ≠ 0 by decide, if_false]
  by_cases hb : inBox (2 * d + 3) p
  · rw [Nat.testBit_and, msec_testBit hM p hb]
    by_cases hsec : surf d p = B.sec
    · have hin := inner_of_sec hsec
      simp only [hb, decide_true, Bool.true_and, hsec, Bool.and_true]
      rw [hMd, testBit_parMask (surf d) (2 * d + 3) _ p hin]
      simp only [flipsI]
      rw [detFlipFin_eq _ T hT q p T le_rfl, if_pos rfl]
      apply nPar_congr
      intro x _
      by_cases hx : inBox (2 * d + 3) x
      · simp only [hx, decide_true, Bool.true_and]
        rw [testBit_two_pow_idx _ hq hx]
      · have : x ≠ q := fun h => hx (h ▸ hq)
        simp [hx, this]
    · simp [hb, hsec]
  · have hs' : ¬ surf d p = B.sec := by rw [surf_none_of_not_inBox hb]; cases B <;> decide
    simp [hb, hs']

/-- The fast logical effect of an in-round item. -/
theorem fastLgX_inr (hM : M = masksOf (surf d) (2 * d + 3)) {T ρ s : ℕ} (hs : s ≤ 7) {c : Pos}
    (hc : inner (2 * d + 3) c) (lk : LocKind) (o : ℕ) :
    fastLgX (fi d B M) (outF (fi d B M) s c lk o) = lgI d T B (.inr ρ s c lk o) := by
  subst hM
  have hL : (masksOf (surf d) (2 * d + 3)).layout = surf d := layout_masksOf _ _ (suppBox_surf d)
  show logParF _ _ = logPar d B ((faultEvent (surf d) B ρ s c lk o).fin (surf d) B T)
  unfold logParF logPar
  congr 1
  apply List.map_congr_left
  intro p hp
  have hd := logPts_data d B p hp
  have hb : inBox (2 * d + 3) p := inner_inBox (by
    by_contra hn; rw [suppBox_surf d p hn] at hd; cases hd)
  have hbr := brun_bridge (surf d) (2 * d + 3) (suppBox_surf d) (7 - s) (s + 1)
    (faultMask (surf d) (2 * d + 3) B s c lk o)
  rw [decodeF_faultMask (surf d) (2 * d + 3) B s c hc lk o] at hbr
  have hdata := (Event.endF_data (surf d) (faultEvent (surf d) B ρ s c lk o) (T - 1 - ρ) p hd)
  simp only [Event.endF, faultEvent] at hdata
  simp only [outF, fi, hL, masksOf_W]
  rw [← brun_end _ s hs]
  simp only [Event.fin, faultEvent]
  cases B
  · simp only [Basis.comp]
    rw [hdata.1, hbr]
    simp [decodeF, hb]
  · simp only [Basis.comp]
    rw [hdata.2, hbr]
    simp [decodeF, hb]

theorem fastLgX_fin (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} {q : Pos} (hq : inBox (2 * d + 3) q) :
    fastLgX (fi d B M) (itemMasks (fi d B M) (.fin q)) = lgI d T B (.fin q) := by
  subst hM
  show logParF _ (2 ^ idx _ q) = logPar d B (fun p => decide (p = q))
  unfold logParF logPar
  congr 1
  apply List.map_congr_left
  intro p hp
  have hd := logPts_data d B p hp
  have hb : inBox (2 * d + 3) p := inner_inBox (by
    by_contra hn; rw [suppBox_surf d p hn] at hd; cases hd)
  exact testBit_two_pow_idx _ hq hb

theorem sec_even {d : ℕ} {B : Basis} {p : Pos} (h : surf d p = B.sec) : p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  unfold surf at h
  split_ifs at h with h1 h2 h3
  · cases B <;> simp [Basis.sec] at h
  · exact ⟨h2.1, h2.2.1⟩
  · exact ⟨h2.1, h2.2.1⟩
  · cases B <;> simp [Basis.sec] at h

theorem flatMap_filter_nil {α β : Type*} (P : α → Bool) (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, P a = false → f a = []) → (l.filter P).flatMap f = l.flatMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_nil P f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases ha : P a = true
    · simp [List.filter_cons, ha, ih]
    · have : P a = false := by simpa using ha
      simp [List.filter_cons, this, ih, h a List.mem_cons_self this]

/-- Scanning the offsets with even target coordinates gives the full scan when only measure qubits contribute. -/
theorem offsPar_scan {β : Type*} (R : ℕ) (c : Pos) (G : Pos → List β)
    (hG : ∀ δ : Pos, ¬ ((c + δ).1 % 2 = 0 ∧ (c + δ).2 % 2 = 0) → G δ = []) :
    (offsPar R c).flatMap G = ((List.range (2 * R + 1)).flatMap fun (i : ℕ) =>
      (List.range (2 * R + 1)).map fun (j : ℕ) => (((i : ℤ) - R), ((j : ℤ) - R))).flatMap G := by
  unfold offsPar
  simp only [List.flatMap_assoc, List.flatMap_map]
  rw [flatMap_filter_nil _ _ (List.range (2 * R + 1))]
  · apply flatMap_congr'
    intro i _
    rw [flatMap_filter_nil]
    intro j _ hj
    apply hG
    simp only [Prod.fst_add, Prod.snd_add, decide_eq_false_iff_not] at hj ⊢
    omega
  · intro i _ hi
    simp only [decide_eq_false_iff_not] at hi
    rw [List.flatMap_eq_nil_iff]
    intro j _
    apply hG
    simp only [Prod.fst_add, Prod.snd_add]
    omega

theorem offs6_eq : offs6 = ((List.range (2 * 6 + 1)).flatMap fun (i : ℕ) =>
    (List.range (2 * 6 + 1)).map fun (j : ℕ) => (((i : ℤ) - (6 : ℕ)), ((j : ℤ) - (6 : ℕ)))) := by
  unfold offs6; norm_num

theorem offs3_eq : offs3 = ((List.range (2 * 3 + 1)).flatMap fun (i : ℕ) =>
    (List.range (2 * 3 + 1)).map fun (j : ℕ) => (((i : ℤ) - (3 : ℕ)), ((j : ℤ) - (3 : ℕ)))) := by
  unfold offs3; norm_num

theorem not_sec_of_odd {d : ℕ} {B : Basis} {p : Pos} (h : ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 0)) : ¬ surf d p = B.sec :=
  fun hs => h (sec_even hs)

theorem fastSigX_inr (hM : M = masksOf (surf d) (2 * d + 3)) {T ρ s : ℕ} (hρ : ρ < T) (hs : s ≤ 7) {c : Pos}
    (hc : inner (2 * d + 3) c) (lk : LocKind) (o : ℕ) :
    fastSigX (fi d B M) (outF (fi d B M) s c lk o) (.inr ρ s c lk o) = sigList d T B (.inr ρ s c lk o) := by
  simp only [fastSigX, sigList]
  rw [offsPar_scan 6 c, ← offs6_eq]
  · apply flatMap_congr'
    intro δ _
    apply filterMap_congr'
    intro j hj
    have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    rw [layBit_inr hM hρ hs hc lk o j hj1 (c + δ)]
    apply if_congr _ rfl rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_comm
  · intro δ hδ
    rw [List.filterMap_eq_nil_iff]
    intro j hj
    have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    rw [layBit_inr hM hρ hs hc lk o j hj1 (c + δ), if_neg]
    simp [not_sec_of_odd hδ]

theorem fastSigX_fin (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) {q : Pos}
    (hq : inBox (2 * d + 3) q) :
    fastSigX (fi d B M) (itemMasks (fi d B M) (.fin q)) (.fin q) = sigList d T B (.fin q) := by
  simp only [fastSigX, sigList]
  apply filterMap_congr'
  intro δ _
  rw [layBit_fin hM hT hq (q + δ)]
  apply if_congr _ rfl rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_comm

theorem rowsOKb_iff (d : ℕ) (B : Basis) (c : Pos) (lg : Bool) (l : List (Pos × ℕ)) :
    rowsOKb d B c lg l = true ↔ rowsOK d B c lg l := by
  match l with
  | [] => simp [rowsOKb, rowsOK]
  | [(δ, j)] => cases lg <;> simp [rowsOKb, rowsOK]
  | [(δ₁, j₁), (δ₂, j₂)] => simp [rowsOKb, rowsOK]
  | _ :: _ :: _ :: _ => simp [rowsOKb, rowsOK]

/-- Items whose fast data are well defined. -/
def ItemOK (d T : ℕ) : Item → Prop
  | .inr ρ s c _ _ => ρ < T ∧ s ≤ 7 ∧ inner (2 * d + 3) c
  | .fin q => inBox (2 * d + 3) q

theorem fast_sig_lg (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) (it : Item) (hit : ItemOK d T it) :
    fastSigX (fi d B M) (itemMasks (fi d B M) it) it = sigList d T B it ∧
    fastLgX (fi d B M) (itemMasks (fi d B M) it) = lgI d T B it := by
  cases it with
  | inr ρ s c lk o =>
    obtain ⟨hρ, hs, hc⟩ := hit
    exact ⟨fastSigX_inr hM hρ hs hc lk o, fastLgX_inr hM hs hc lk o⟩
  | fin q => exact ⟨fastSigX_fin hM hT hit, fastLgX_fin hM hit⟩

/-- **Correctness of the per-outcome check.** -/
theorem faultOK_of_fast (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) (it : Item)
    (hit : ItemOK d T it) (h : fastFaultOK (fi d B M) T it = true) : faultOK d T B it := by
  obtain ⟨hs, hl⟩ := fast_sig_lg hM hT it hit
  unfold fastFaultOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [hs] at h1 h2 h3 h4
  rw [hl] at h2 h4
  have hd : (fi d B M).d = d := rfl
  have hB : (fi d B M).B = B := rfl
  rw [hd, hB, rowsOKb_iff] at h4
  refine ⟨h1, fun hlg => ?_, h3, h4⟩
  rcases h2 with h2 | h2
  · rw [hlg] at h2; cases h2
  · exact h2

theorem inner_of_qubit {d : ℕ} {c : Pos} (h : surf d c ≠ .none) : inner (2 * d + 3) c := by
  by_contra hn
  exact h (suppBox_surf d c hn)

theorem mem_itemsNear_ok {T : ℕ} {m : Pos} {r : ℕ} {it : Item} (h : it ∈ itemsNear d T m r) : ItemOK d T it := by
  unfold itemsNear blk finPart at h
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_flatMap, List.mem_range] at h
    obtain ⟨ρ, hρ, s, hs, δ, -, hit⟩ := h
    obtain ⟨lk, o, hloc, -, rfl⟩ := mem_itemsAt.mp hit
    exact ⟨(mem_roundsNear hρ).1, by omega, inner_of_qubit (locAt_some_kind hloc)⟩
  · split_ifs at h
    · simp only [List.mem_filterMap] at h
      obtain ⟨δ, -, hδ⟩ := h
      split_ifs at hδ with hq
      simp only [Option.some.injEq] at hδ
      subst hδ
      exact inner_inBox (inner_of_qubit (by rw [hq]; decide))
    · simp at h

theorem fastFlipX_eq (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) (it : Item) (hit : ItemOK d T it)
    (m : Pos) (hm : surf d m = B.sec) (r : ℕ) (hr : r ≤ T) :
    fastFlipX (fi d B M) T (itemMasks (fi d B M) it) it m r = flipsI d T B it m r := by
  cases it with
  | inr ρ s c lk o =>
    obtain ⟨hρ, hs, hc⟩ := hit
    simp only [fastFlipX, itemMasks]
    split_ifs with h1 h2
    · subst h1
      rw [layBit_inr hM hρ hs hc lk o 0 (by norm_num) m]
      simp [hm]
    · subst h2
      rw [layBit_inr hM hρ hs hc lk o 1 le_rfl m]
      simp [hm]
    · simp only [flipsI]
      rw [detFlipIn_eq (surf d) B T ρ s hρ c lk o m hm r hr]
      simp [h1, h2]
  | fin q =>
    simp only [fastFlipX, itemMasks]
    by_cases h1 : r = T
    · subst h1
      have := layBit_fin (B := B) hM hT hit m
      simp only [itemMasks] at this
      rw [this]
      simp [hm]
    · simp only [flipsI]
      rw [detFlipFin_eq _ T hT q m r hr]
      simp [h1]

theorem fastOthersX_eq (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) (it : Item)
    (hit : ItemOK d T it) (m : Pos) (r : ℕ) :
    fastOthersX (fi d B M) T m r (itemMasks (fi d B M) it) it = othersI d T B m r it := by
  cases it with
  | inr ρ s c lk o =>
    obtain ⟨hρ, hs, hc⟩ := hit
    simp only [fastOthersX, othersI]
    rw [offsPar_scan 3 c, ← offs3_eq]
    · apply flatMap_congr'
      intro δ _
      apply filterMap_congr'
      intro j hj
      have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      have hb : layBit (fi d B M) (itemMasks (fi d B M) (.inr ρ s c lk o)) j (c + δ) =
          (decide (surf d (c + δ) = B.sec) && flipsI d T B (.inr ρ s c lk o) (c + δ) (ρ + j)) :=
        layBit_inr hM hρ hs hc lk o j hj1 (c + δ)
      apply if_congr _ rfl rfl
      rw [hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      tauto
    · intro δ hδ
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      have hb : layBit (fi d B M) (itemMasks (fi d B M) (.inr ρ s c lk o)) j (c + δ) =
          (decide (surf d (c + δ) = B.sec) && flipsI d T B (.inr ρ s c lk o) (c + δ) (ρ + j)) :=
        layBit_inr hM hρ hs hc lk o j hj1 (c + δ)
      apply if_neg
      rw [hb]
      simp [not_sec_of_odd hδ]
  | fin q =>
    simp only [fastOthersX, othersI]
    apply filterMap_congr'
    intro δ _
    have hb : layBit (fi d B M) (itemMasks (fi d B M) (.fin q)) 1 (q + δ) =
        (decide (surf d (q + δ) = B.sec) && flipsI d T B (.fin q) (q + δ) T) := layBit_fin hM hT hit (q + δ)
    apply if_congr _ rfl rfl
    rw [hb]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- **The fast key list is the key list** (for a sector point `m` and `r ≤ T`). -/
theorem fastKeyList_eq (hM : M = masksOf (surf d) (2 * d + 3)) {T : ℕ} (hT : 1 ≤ T) (m : Pos)
    (hm : surf d m = B.sec) (r : ℕ) (hr : r ≤ T) :
    fastKeyList (fi d B M) T m r = keyList d T B m r := by
  have hL : (fi d B M).M.layout = surf d := by
    show M.layout = surf d
    rw [hM]; exact layout_masksOf _ _ (suppBox_surf d)
  unfold fastKeyList
  rw [keyList_eq, hL, ← itemsNear_eq_L]
  apply filterMap_congr'
  intro it hit
  have hok := mem_itemsNear_ok hit
  unfold fastKeyF keyF keyI
  dsimp only
  rw [fastOthersX_eq hM hT it hok m r, (fast_sig_lg hM hT it hok).2]
  exact if_congr (by rw [fastFlipX_eq hM hT it hok m hm r hr]) rfl rfl

end QEC.Circ
