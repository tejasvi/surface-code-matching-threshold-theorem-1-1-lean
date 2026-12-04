module

public import QEC.Circuit.TransferKey

@[expose] public section

/-!
# Per-outcome facts and their transfer

`sigList d T B it` lists the changed detectors of an item relative to its point and round (scan over `[-6,6]²` and
the two layers; the scan is complete by `flips_inr_supp`). `faultOK` collects the per-outcome facts used for
Theorem 1.1: at most two changed detectors, all within distance 3; a logical flip only with exactly one; the rows of
the ends of the edge. `faultOK_transfer` moves them between instances with matching radius-7 windows.
-/

namespace QEC.Circ

theorem nPar_true {L : Layout} {f : Pos → Bool} {p : Pos} (h : nPar L f p = true) :
    ∃ k, k < 4 ∧ L (p + dZ k) = .data ∧ f (p + dZ k) = true := by
  simp only [nPar, accZ] at h
  by_contra hn
  push_neg at hn
  have h0 : ∀ k, k < 4 → (decide (L (p + dZ k) = .data) && f (p + dZ k)) = false := by
    intro k hk
    by_cases hd : L (p + dZ k) = .data
    · have := hn k hk hd
      simp [hd, this]
    · simp [hd]
  rw [h0 0 (by norm_num), h0 1 (by norm_num), h0 2 (by norm_num), h0 3 (by norm_num)] at h
  simp at h

theorem near_mono {c p : Pos} {a b : ℤ} (h : near c a p) (hab : a ≤ b) : near c b p := by
  unfold near at *; omega

/-- **Support of the detector changes of an in-round outcome** (any layout). -/
theorem flips_inr_supp (L : Layout) (B : Basis) (T ρ s : ℕ) (hρ : ρ < T) (c : Pos) (lk : LocKind) (o : ℕ)
    (p : Pos) (hp : L p = B.sec) (q : ℕ) (hq : q ≤ T) (h : detFlipIn L B T ρ s c lk o p q = true) :
    near c 6 p ∧ (q = ρ ∨ q = ρ + 1) := by
  rw [detFlipIn_eq L B T ρ s hρ c lk o p hp q hq] at h
  dsimp only at h
  have hS8 : ∀ p', (faultEvent L B ρ s c lk o).out0 L p' = true → near c 5 p' := by
    intro p' hp'
    simp only [Event.out0, faultEvent] at hp'
    by_contra hn
    have hsupp := (runSteps_agree (L₁ := L) (L₂ := L) (c := c) false (6 - s) (s + 1) 1 _
      (faultFrame_supp L B s c lk o) (fun _ _ => rfl)).2
    have hx : (runSteps L false (s + 1) (6 - s) (faultFrame L B s c lk o)).x p' = false :=
      (hsupp.mono (by have := cxCount_le (s + 1) (6 - s); omega) p' hn).1
    have hne : p' ≠ c := fun h' => hn (h' ▸ (by unfold near; omega))
    simp [hx, hne] at hp'
  have hb : (faultEvent L B ρ s c lk o).bPar L B p = true → near c 6 p := by
    intro hp'
    simp only [Event.bPar] at hp'
    obtain ⟨k, hk, -, hf⟩ := nPar_true hp'
    have hsupp := endF0_supp L B ρ s c lk o
    by_contra hn
    have hfar : ¬ near c 5 (p + dZ k) := by
      intro hc
      apply hn
      have := dZ_bound k
      unfold near at hc ⊢
      simp only [Prod.fst_add, Prod.snd_add] at hc
      omega
    have h0 := hsupp _ hfar
    cases B
    · exact absurd hf (by simp only [Basis.comp]; rw [h0.1]; decide)
    · exact absurd hf (by simp only [Basis.comp]; rw [h0.2]; decide)
  split_ifs at h with h1 h2
  · exact ⟨near_mono (hS8 p h) (by norm_num), Or.inl h1⟩
  · refine ⟨?_, Or.inr h2⟩
    by_cases ha : (faultEvent L B ρ s c lk o).out0 L p = true
    · exact near_mono (hS8 p ha) (by norm_num)
    · apply hb
      have ha' : (faultEvent L B ρ s c lk o).out0 L p = false := by simpa using ha
      rw [ha', Bool.false_xor] at h
      exact h

theorem bPar_transfer' {L L' : Layout} {τ c p : Pos} (hA : AgreeOn L (L'.shift τ) c 5)
    (hAp : AgreeOn L (L'.shift τ) p 1) (B : Basis) (ρ ρ' s : ℕ) (lk : LocKind) (o : ℕ) :
    (faultEvent L B ρ s c lk o).bPar L B p = (faultEvent L' B ρ' s (c + τ) lk o).bPar L' B (p + τ) := by
  simp only [Event.bPar]
  rw [endF0_transfer hA B ρ ρ' s lk o]
  apply nPar_transfer hAp
  intro q _
  exact comp_shift B _ τ q

/-- Transfer of detector changes in the radius-6 ball (layouts agreeing on the radius-7 ball). -/
theorem detFlipIn_transfer' {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 7) (B : Basis)
    {T T' ρ ρ' : ℕ} (hρ : ρ < T) (hρ' : ρ' < T') (s : ℕ) (lk : LocKind) (o : ℕ) (p : Pos) (hp : near c 6 p)
    (hsec : L p = B.sec) (j : ℕ) (hj : ρ + j ≤ T) (hj' : ρ' + j ≤ T') :
    detFlipIn L B T ρ s c lk o p (ρ + j) = detFlipIn L' B T' ρ' s (c + τ) lk o (p + τ) (ρ' + j) := by
  have hA5 : AgreeOn L (L'.shift τ) c 5 := hA.mono (by norm_num)
  have hAp : AgreeOn L (L'.shift τ) p 1 := fun x hx => hA x (by unfold near at *; omega)
  have hsec' : L' (p + τ) = B.sec := by
    have := hA p (near_mono hp (by norm_num))
    rw [shift_apply] at this
    rw [← this, hsec]
  rw [detFlipIn_eq L B T ρ s hρ c lk o p hsec _ hj, detFlipIn_eq L' B T' ρ' s hρ' _ lk o _ hsec' _ hj']
  simp only [Nat.add_eq_left, Nat.add_left_cancel_iff]
  rw [out0_transfer hA5 B ρ ρ' s lk o p, bPar_transfer' hA5 hAp B ρ ρ' s lk o]

/-- Offsets `[-6, 6]²`. -/
def offs6 : List Pos :=
  ((List.range 13).flatMap fun (i : ℕ) => (List.range 13).map fun (j : ℕ) => (((i : ℤ) - 6), ((j : ℤ) - 6)))

theorem mem_offs6 {δ : Pos} : δ ∈ offs6 ↔ (-6 ≤ δ.1 ∧ δ.1 ≤ 6 ∧ -6 ≤ δ.2 ∧ δ.2 ≤ 6) := by
  constructor
  · intro h
    unfold offs6 at h
    rw [List.mem_flatMap] at h
    obtain ⟨i, hi, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    rw [List.mem_range] at hi hj
    simp only
    omega
  · intro h
    unfold offs6
    rw [List.mem_flatMap]
    refine ⟨(δ.1 + 6).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(δ.2 + 6).toNat, List.mem_range.mpr (by omega), ?_⟩
    have h1 : (((δ.1 + 6).toNat : ℕ) : ℤ) = δ.1 + 6 := Int.toNat_of_nonneg (by omega)
    have h2 : (((δ.2 + 6).toNat : ℕ) : ℤ) = δ.2 + 6 := Int.toNat_of_nonneg (by omega)
    ext
    · simp only [h1]; ring
    · simp only [h2]; ring

set_option maxRecDepth 20000 in
theorem offs6_nodup : offs6.Nodup := by decide

/-- The changed detectors of an item, relative to its point and round. -/
def sigList (d T : ℕ) (B : Basis) : Item → List (Pos × ℕ)
  | it@(.inr ρ _ c _ _) => offs6.flatMap fun δ => [0, 1].filterMap fun j =>
      if flipsI d T B it (c + δ) (ρ + j) = true ∧ surf d (c + δ) = B.sec then some (δ, j) else none
  | it@(.fin q) => diag4.filterMap fun δ =>
      if flipsI d T B it (q + δ) T = true ∧ surf d (q + δ) = B.sec then some (δ, 0) else none

/-- The point of an item. -/
def Item.pt : Item → Pos
  | .inr _ _ c _ _ => c
  | .fin q => q

/-- The row of a point (`y` in basis `Z`, `x` in basis `X`). -/
def rowOf : Basis → Pos → ℤ
  | .Z, p => p.2
  | .X, p => p.1

/-- The row conditions of the edge of an item (Lemma 2.1(c,d)). -/
def rowsOK (d : ℕ) (B : Basis) (c : Pos) (lg : Bool) : List (Pos × ℕ) → Prop
  | [(δ, _)] => if lg then rowOf B (c + δ) = 2 else 2 * (d : ℤ) - rowOf B (c + δ) = 2
  | [(δ₁, _), (δ₂, _)] => -2 ≤ rowOf B (c + δ₁) - rowOf B (c + δ₂) ∧ rowOf B (c + δ₁) - rowOf B (c + δ₂) ≤ 2
  | _ => True

/-- **The per-outcome facts** of an item. -/
def faultOK (d T : ℕ) (B : Basis) (it : Item) : Prop :=
  (sigList d T B it).length ≤ 2 ∧ (lgI d T B it = true → (sigList d T B it).length = 1) ∧
    (∀ x ∈ sigList d T B it, -3 ≤ x.1.1 ∧ x.1.1 ≤ 3 ∧ -3 ≤ x.1.2 ∧ x.1.2 ≤ 3) ∧
    rowsOK d B it.pt (lgI d T B it) (sigList d T B it)

/-- Window hypotheses for the transfer of an outcome at `c` (round `ρ`) to `c'` (round `ρ'`). -/
structure FaultMatch (d d' T T' : ℕ) (B : Basis) (c c' : Pos) (ρ ρ' : ℕ) : Prop where
  agree : AgreeOn (surf d) ((surf d').shift (c' - c)) c 7
  logw : ∀ δ : Pos, -6 ≤ δ.1 ∧ δ.1 ≤ 6 ∧ -6 ≤ δ.2 ∧ δ.2 ≤ 6 → (logRow B (c + δ) ↔ logRow B (c' + δ))
  row2 : ∀ δ : Pos, -6 ≤ δ.1 ∧ δ.1 ≤ 6 ∧ -6 ≤ δ.2 ∧ δ.2 ≤ 6 → (rowOf B (c + δ) = 2 ↔ rowOf B (c' + δ) = 2)
  rowT : ∀ δ : Pos, -6 ≤ δ.1 ∧ δ.1 ≤ 6 ∧ -6 ≤ δ.2 ∧ δ.2 ≤ 6 →
    (2 * (d : ℤ) - rowOf B (c + δ) = 2 ↔ 2 * (d' : ℤ) - rowOf B (c' + δ) = 2)
  r0 : ρ = 0 ↔ ρ' = 0
  hρ : ρ < T
  hρ' : ρ' < T'
  hT : 1 ≤ T
  hT' : 1 ≤ T'

theorem rowOf_sub (B : Basis) (c c' a b : Pos) :
    rowOf B (c + a) - rowOf B (c + b) = rowOf B (c' + a) - rowOf B (c' + b) := by
  cases B <;> simp only [rowOf, Prod.snd_add, Prod.fst_add] <;> ring

theorem rowsOK_transfer {d d' T T' : ℕ} {B : Basis} {c c' : Pos} {ρ ρ' : ℕ} (h : FaultMatch d d' T T' B c c' ρ ρ')
    (lg : Bool) (l : List (Pos × ℕ)) (hl : ∀ x ∈ l, -6 ≤ x.1.1 ∧ x.1.1 ≤ 6 ∧ -6 ≤ x.1.2 ∧ x.1.2 ≤ 6) :
    rowsOK d B c lg l ↔ rowsOK d' B c' lg l := by
  match l, hl with
  | [], _ => exact Iff.rfl
  | [(δ, j)], hl =>
    have hb := hl (δ, j) List.mem_cons_self
    simp only [rowsOK]
    cases lg
    · simp only [Bool.false_eq_true, if_false]; exact h.rowT δ hb
    · simp only [if_true]; exact h.row2 δ hb
  | [(δ₁, j₁), (δ₂, j₂)], _ =>
    simp only [rowsOK]
    rw [rowOf_sub B c c' δ₁ δ₂]
  | _ :: _ :: _ :: _, _ => exact Iff.rfl

theorem mem_sigList_inr {d T : ℕ} {B : Basis} {ρ s : ℕ} {c : Pos} {lk : LocKind} {o : ℕ} {x : Pos × ℕ}
    (hx : x ∈ sigList d T B (.inr ρ s c lk o)) :
    x.1 ∈ offs6 ∧ x.2 ≤ 1 ∧ flipsI d T B (.inr ρ s c lk o) (c + x.1) (ρ + x.2) = true ∧
      surf d (c + x.1) = B.sec := by
  simp only [sigList, List.mem_flatMap, List.mem_filterMap] at hx
  obtain ⟨δ, hδ, j, hj, hx⟩ := hx
  split_ifs at hx with hc
  simp only [Option.some.injEq] at hx
  subst hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  exact ⟨hδ, by omega, hc.1, hc.2⟩

theorem mem_sigList_fin {d T : ℕ} {B : Basis} {q : Pos} {x : Pos × ℕ} (hx : x ∈ sigList d T B (.fin q)) :
    x.1 ∈ diag4 ∧ x.2 = 0 ∧ flipsI d T B (.fin q) (q + x.1) T = true ∧ surf d (q + x.1) = B.sec := by
  simp only [sigList, List.mem_filterMap] at hx
  obtain ⟨δ, hδ, hx⟩ := hx
  split_ifs at hx with hc
  simp only [Option.some.injEq] at hx
  subst hx
  exact ⟨hδ, rfl, hc.1, hc.2⟩

theorem faultOK_iff_of {d d' T T' : ℕ} {B : Basis} {c c' : Pos} {ρ ρ' : ℕ} (h : FaultMatch d d' T T' B c c' ρ ρ')
    {it it' : Item} (hpt : it.pt = c) (hpt' : it'.pt = c') (hsig : sigList d T B it = sigList d' T' B it')
    (hlg : lgI d T B it = lgI d' T' B it')
    (hb : ∀ x ∈ sigList d T B it, -6 ≤ x.1.1 ∧ x.1.1 ≤ 6 ∧ -6 ≤ x.1.2 ∧ x.1.2 ≤ 6) :
    faultOK d T B it ↔ faultOK d' T' B it' := by
  unfold faultOK
  rw [hpt, hpt', ← hsig, ← hlg, rowsOK_transfer h _ _ hb]

/-- **Transfer of the per-outcome facts of an in-round outcome.** -/
theorem faultOK_inr_transfer {d d' T T' : ℕ} {B : Basis} {c c' : Pos} {ρ ρ' : ℕ}
    (h : FaultMatch d d' T T' B c c' ρ ρ') (s : ℕ) (lk : LocKind) (o : ℕ) :
    faultOK d T B (.inr ρ s c lk o) ↔ faultOK d' T' B (.inr ρ' s c' lk o) := by
  set τ := c' - c with hτ
  have hcτ : c + τ = c' := by rw [hτ]; abel
  have hsig : sigList d T B (.inr ρ s c lk o) = sigList d' T' B (.inr ρ' s c' lk o) := by
    simp only [sigList]
    apply flatMap_congr'
    intro δ hδ
    have hδb := mem_offs6.mp hδ
    apply filterMap_congr'
    intro j hj
    have hj1 : j ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have hp : near c 6 (c + δ) := by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
    have hpos : c + δ + τ = c' + δ := by rw [← hcτ]; abel
    have hs : surf d (c + δ) = surf d' (c' + δ) := by
      rw [h.agree _ (near_mono hp (by norm_num)), shift_apply, hpos]
    by_cases hsec : surf d (c + δ) = B.sec
    · have hf := detFlipIn_transfer' h.agree B h.hρ h.hρ' s lk o (c + δ) hp hsec j (by have := h.hρ; omega)
        (by have := h.hρ'; omega)
      rw [hcτ, hpos] at hf
      have hiff : (flipsI d T B (.inr ρ s c lk o) (c + δ) (ρ + j) = true ∧ surf d (c + δ) = B.sec) ↔
          (flipsI d' T' B (.inr ρ' s c' lk o) (c' + δ) (ρ' + j) = true ∧ surf d' (c' + δ) = B.sec) := by
        simp only [flipsI]; rw [hf, hs]
      exact if_congr hiff rfl rfl
    · have hsec' : ¬ surf d' (c' + δ) = B.sec := by rw [← hs]; exact hsec
      rw [if_neg (fun hh => hsec hh.2), if_neg (fun hh => hsec' hh.2)]
  have hlg : lgI d T B (.inr ρ s c lk o) = lgI d' T' B (.inr ρ' s c' lk o) := by
    rw [← hcτ]
    apply lgI_inr_transfer (h.agree.mono (by norm_num))
    intro δ hδ
    rw [hcτ]
    exact h.logw δ (by omega)
  apply faultOK_iff_of h rfl rfl hsig hlg
  intro x hx
  exact mem_offs6.mp (mem_sigList_inr hx).1

/-- **Transfer of the per-outcome facts of a final measurement error.** -/
theorem faultOK_fin_transfer {d d' T T' : ℕ} {B : Basis} {q q' : Pos} {ρ ρ' : ℕ}
    (h : FaultMatch d d' T T' B q q' ρ ρ') (hq : surf d q = .data) :
    faultOK d T B (.fin q) ↔ faultOK d' T' B (.fin q') := by
  set τ := q' - q with hτ
  have hqτ : q + τ = q' := by rw [hτ]; abel
  have hq' : surf d' q' = .data := by
    have := h.agree q (by unfold near; omega)
    rw [shift_apply, hqτ] at this
    rw [← this]; exact hq
  have hsig : sigList d T B (.fin q) = sigList d' T' B (.fin q') := by
    simp only [sigList]
    apply filterMap_congr'
    intro δ hδ
    have hδb := mem_diag4 hδ
    have hp : near q 1 (q + δ) := by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
    have hpos : q + δ + τ = q' + δ := by rw [← hqτ]; abel
    have hs : surf d (q + δ) = surf d' (q' + δ) := by
      rw [h.agree _ (near_mono hp (by norm_num)), shift_apply, hpos]
    have hA1 : AgreeOn (surf d) ((surf d').shift τ) (q + δ) 1 := fun x hx =>
      h.agree x (by unfold near at *; omega)
    have hf := flipsI_fin_transfer (d := d) (d' := d') (B := B) (τ := τ) h.hT h.hT' q (q + δ) hA1
    rw [hqτ, hpos] at hf
    have hiff : (flipsI d T B (.fin q) (q + δ) T = true ∧ surf d (q + δ) = B.sec) ↔
        (flipsI d' T' B (.fin q') (q' + δ) T' = true ∧ surf d' (q' + δ) = B.sec) := by rw [hf, hs]
    exact if_congr hiff rfl rfl
  have hlg : lgI d T B (.fin q) = lgI d' T' B (.fin q') := by
    rw [← hqτ]
    apply lgI_fin_transfer hq (by rw [hqτ]; exact hq')
    intro δ hδ
    rw [hqτ]
    exact h.logw δ (by omega)
  apply faultOK_iff_of h rfl rfl hsig hlg
  intro x hx
  have := mem_diag4 (mem_sigList_fin hx).1
  omega

end QEC.Circ
