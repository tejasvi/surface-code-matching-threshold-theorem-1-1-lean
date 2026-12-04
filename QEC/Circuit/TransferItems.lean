module

public import QEC.Circuit.Transfer

@[expose] public section

/-!
# Transfer of items and of the key lists of detectors

For two instances whose layouts agree near the detector after translation (radius 9) and whose layers have the same
class (`r = 0`, `r = 1`, `r < T` correspond), the weighted key lists of the detectors are equal
(`keyList_transfer`). Hence their coefficient multisets are equal (by `typeMult_eq`).
-/

namespace QEC.Circ

theorem endF0_supp (L : Layout) (B : Basis) (ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) :
    SuppIn ((faultEvent L B ρ s c lk o).endF L 0) c 5 := by
  have h := runSteps_agree (L₁ := L) (L₂ := L) (c := c) false (7 - s) (s + 1) 1 _
    (faultFrame_supp L B s c lk o) (fun _ _ => rfl)
  exact h.2.mono (by have := cxCount_le (s + 1) (7 - s); omega)

theorem logPar_congr (d : ℕ) (B : Basis) {f g : Pos → Bool} (h : ∀ p ∈ logPts d B, f p = g p) :
    logPar d B f = logPar d B g := by
  unfold logPar
  rw [List.map_congr_left h]

/-- The logical effect of an in-round outcome as a window count. -/
theorem lgI_inr_local (d T : ℕ) (B : Basis) (ρ s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) :
    lgI d T B (.inr ρ s c lk o) = decide (Odd (offs5.countP (fun δ => decide (logRow B (c + δ)) &&
      (decide (surf d (c + δ) = .data) &&
        B.comp ((faultEvent (surf d) B ρ s c lk o).endF (surf d) 0) (c + δ))))) := by
  have h1 : lgI d T B (.inr ρ s c lk o) = logPar d B (fun p => decide (surf d p = .data) &&
      B.comp ((faultEvent (surf d) B ρ s c lk o).endF (surf d) 0) p) := by
    show logPar d B ((faultEvent (surf d) B ρ s c lk o).fin (surf d) B T) = _
    apply logPar_congr
    intro p hp
    have hd := logPts_data d B p hp
    simp only [Event.fin, hd, decide_true, Bool.true_and]
    cases B
    · exact ((faultEvent (surf d) _ ρ s c lk o).endF_data (surf d) _ p hd).1
    · exact ((faultEvent (surf d) _ ρ s c lk o).endF_data (surf d) _ p hd).2
  rw [h1, logPar_local d B c]
  intro p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨?_, hp.1⟩
  by_contra hn
  have := endF0_supp (surf d) B ρ s c lk o p hn
  cases B
  · exact absurd hp.2 (by simp only [Basis.comp]; rw [this.1]; decide)
  · exact absurd hp.2 (by simp only [Basis.comp]; rw [this.2]; decide)

/-- **Transfer of the logical effect of an in-round outcome.** -/
theorem lgI_inr_transfer {d d' T T' : ℕ} {B : Basis} {τ c : Pos}
    (hA : AgreeOn (surf d) ((surf d').shift τ) c 5)
    (hlog : ∀ δ : Pos, -5 ≤ δ.1 ∧ δ.1 ≤ 5 ∧ -5 ≤ δ.2 ∧ δ.2 ≤ 5 → (logRow B (c + δ) ↔ logRow B (c + τ + δ)))
    (ρ ρ' s : ℕ) (lk : LocKind) (o : ℕ) :
    lgI d T B (.inr ρ s c lk o) = lgI d' T' B (.inr ρ' s (c + τ) lk o) := by
  rw [lgI_inr_local, lgI_inr_local, endF0_transfer hA B ρ ρ' s lk o]
  congr 2
  apply List.countP_congr
  intro δ hδ
  have hb := mem_offs5.mp hδ
  have hnear : near c 5 (c + δ) := by
    simp only [near, Prod.fst_add, Prod.snd_add]; omega
  have hk : surf d (c + δ) = surf d' (c + τ + δ) := by
    rw [hA _ hnear, shift_apply]; congr 1; abel
  rw [hk, comp_shift, show c + δ + τ = c + τ + δ by abel]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlog δ hb]

/-- **Transfer of the detector changes of a final measurement error.** -/
theorem flipsI_fin_transfer {d d' T T' : ℕ} {B : Basis} {τ : Pos} (hT : 1 ≤ T) (hT' : 1 ≤ T') (q p : Pos)
    (hA : AgreeOn (surf d) ((surf d').shift τ) p 1) :
    flipsI d T B (.fin q) p T = flipsI d' T' B (.fin (q + τ)) (p + τ) T' := by
  simp only [flipsI]
  rw [detFlipFin_eq _ T hT q p T le_rfl, detFlipFin_eq _ T' hT' _ _ T' le_rfl]
  simp only [if_true]
  apply nPar_transfer hA
  intro x _
  simp

/-- **Transfer of the logical effect of a final measurement error.** -/
theorem lgI_fin_transfer {d d' T T' : ℕ} {B : Basis} {τ q : Pos} (hq : surf d q = .data)
    (hq' : surf d' (q + τ) = .data)
    (hlog : ∀ δ : Pos, -5 ≤ δ.1 ∧ δ.1 ≤ 5 ∧ -5 ≤ δ.2 ∧ δ.2 ≤ 5 → (logRow B (q + δ) ↔ logRow B (q + τ + δ))) :
    lgI d T B (.fin q) = lgI d' T' B (.fin (q + τ)) := by
  simp only [lgI, logFlipFin]
  rw [logPar_local d B q, logPar_local d' B (q + τ)]
  · congr 2
    apply List.countP_congr
    intro δ hδ
    have hb := mem_offs5.mp hδ
    have e1 : (q + δ = q) ↔ δ = 0 :=
      ⟨fun h => by simpa using congrArg (· - q) h, fun h => by simp [h]⟩
    have e2 : (q + τ + δ = q + τ) ↔ δ = 0 :=
      ⟨fun h => by simpa using congrArg (· - (q + τ)) h, fun h => by simp [h]⟩
    have e3 := hlog δ hb
    by_cases h0 : δ = 0
    · simp only [h0, add_zero, decide_true, Bool.and_true] at e3 ⊢
      simp only [e3]
    · have n1 : ¬ (q + δ = q) := fun h => h0 (e1.mp h)
      have n2 : ¬ (q + τ + δ = q + τ) := fun h => h0 (e2.mp h)
      simp [n1, n2]
  · intro p hp
    simp only [decide_eq_true_eq] at hp
    subst hp
    exact ⟨by unfold near; omega, hq'⟩
  · intro p hp
    simp only [decide_eq_true_eq] at hp
    subst hp
    exact ⟨by unfold near; omega, hq⟩

/-! ## Key lists of detectors -/

theorem filterMap_flatMap' {α β γ : Type*} (f : β → Option γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).filterMap f = l.flatMap (fun a => (g a).filterMap f)
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, List.filterMap_append, filterMap_flatMap' f g l]

theorem flatMap_congr' {α β : Type*} {g g' : α → List β} :
    ∀ l : List α, (∀ a ∈ l, g a = g' a) → l.flatMap g = l.flatMap g'
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, flatMap_congr' l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem filterMap_congr' {α β : Type*} {f f' : α → Option β} :
    ∀ l : List α, (∀ a ∈ l, f a = f' a) → l.filterMap f = l.filterMap f'
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons]
    rw [h a List.mem_cons_self, filterMap_congr' l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mem_offs3 {δ : Pos} (h : δ ∈ offs3) : -3 ≤ δ.1 ∧ δ.1 ≤ 3 ∧ -3 ≤ δ.2 ∧ δ.2 ≤ 3 := by
  unfold offs3 at h
  rw [List.mem_flatMap] at h
  obtain ⟨i, hi, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨j, hj, rfl⟩ := h
  rw [List.mem_range] at hi hj
  simp only
  omega

theorem mem_diag4 {δ : Pos} (h : δ ∈ diag4) : -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1 := by
  simp only [diag4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Window and layer hypotheses for the transfer of a detector. -/
structure DetMatch (d d' T T' : ℕ) (B : Basis) (m m' : Pos) (r r' : ℕ) : Prop where
  agree : AgreeOn (surf d) ((surf d').shift (m' - m)) m 9
  logw : ∀ p, near m 8 p → (logRow B p ↔ logRow B (p + (m' - m)))
  r0 : r = 0 ↔ r' = 0
  r1 : r = 1 ↔ r' = 1
  rT : r < T ↔ r' < T'
  hr : r ≤ T
  hr' : r' ≤ T'
  hT : 1 ≤ T
  hT' : 1 ≤ T'
  sec : surf d m = B.sec

/-- The weighted key of an item for `D_{m,r}` (as in `keyList`). -/
def keyF (d T : ℕ) (B : Basis) (m : Pos) (r : ℕ) (it : Item) : Option ((List (Pos × ℤ) × Bool) × ℕ) :=
  if flipsI d T B it m r = true then some (keyI d T B m r it, wI it) else none

theorem keyList_eq (d T : ℕ) (B : Basis) (m : Pos) (r : ℕ) :
    keyList d T B m r = (itemsNear d T m r).filterMap (keyF d T B m r) := rfl

theorem near_add_of {m c : Pos} {a b : ℤ} (hc : near m a c) (δ : Pos) (hδ : -b ≤ δ.1 ∧ δ.1 ≤ b ∧ -b ≤ δ.2 ∧ δ.2 ≤ b) :
    near m (a + b) (c + δ) := by
  unfold near at *
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem keyF_inr_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r')
    {ρ ρ' j : ℕ} (hj : j ≤ 1) (hrj : r = ρ + j) (hrj' : r' = ρ' + j) (hρT : ρ < T) (hρT' : ρ' < T')
    (s : ℕ) (δ : Pos) (hδ : δ ∈ offs3) (lk : LocKind) (o : ℕ) :
    keyF d T B m r (.inr ρ s (m + δ) lk o) = keyF d' T' B m' r' (.inr ρ' s (m' + δ) lk o) := by
  have hδb := mem_offs3 hδ
  set τ := m' - m with hτ
  have hm' : m' = m + τ := by rw [hτ]; abel
  have hc' : m' + δ = m + δ + τ := by rw [hm']; abel
  have hcm : near m 3 (m + δ) := by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
  have hA5 : AgreeOn (surf d) ((surf d').shift τ) (m + δ) 5 := fun p hp =>
    h.agree p (by unfold near at *; omega)
  have hflip : ∀ p : Pos, near (m + δ) 4 p → surf d p = B.sec → ∀ j' : ℕ, ρ + j' ≤ T → ρ' + j' ≤ T' →
      flipsI d T B (.inr ρ s (m + δ) lk o) p (ρ + j') =
        flipsI d' T' B (.inr ρ' s (m' + δ) lk o) (p + τ) (ρ' + j') := by
    intro p hp hsec j' h1 h2
    simp only [flipsI]
    rw [hc']
    exact detFlipIn_transfer hA5 B hρT hρT' s lk o p hp hsec j' h1 h2
  have hsurf : ∀ p : Pos, near m 9 p → surf d p = surf d' (p + τ) := fun p hp => h.agree p hp
  -- the change of the detector itself
  have hhit : flipsI d T B (.inr ρ s (m + δ) lk o) m r = flipsI d' T' B (.inr ρ' s (m' + δ) lk o) m' r' := by
    have hmτ : m + τ = m' := by rw [hτ]; abel
    have := hflip m (by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega) h.sec j
      (by have := h.hr; omega) (by have := h.hr'; omega)
    rw [hmτ, ← hrj, ← hrj'] at this
    exact this
  -- the other detectors
  have hoth : othersI d T B m r (.inr ρ s (m + δ) lk o) = othersI d' T' B m' r' (.inr ρ' s (m' + δ) lk o) := by
    simp only [othersI]
    apply flatMap_congr'
    intro δ' hδ'
    have hδ'b := mem_offs3 hδ'
    apply filterMap_congr'
    intro j' hj'
    have hj'1 : j' ≤ 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'; omega
    have hp4 : near (m + δ) 4 (m + δ + δ') := by
      unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
    have hp9 : near m 9 (m + δ + δ') := by
      unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
    have hpos : m' + δ + δ' = m + δ + δ' + τ := by rw [hc']; abel
    have hs : surf d (m + δ + δ') = surf d' (m' + δ + δ') := by rw [hsurf _ hp9, hpos]
    have hc3 : (m + δ + δ' = m ∧ ρ + j' = r) ↔ (m' + δ + δ' = m' ∧ ρ' + j' = r') := by
      rw [hpos, hm', hrj, hrj']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨add_right_cancel h1, by omega⟩
    have hval : ((m + δ + δ' - m, ((ρ + j' : ℕ) : ℤ) - (r : ℤ)) : Pos × ℤ) =
        (m' + δ + δ' - m', ((ρ' + j' : ℕ) : ℤ) - (r' : ℤ)) := by
      rw [hm', hrj, hrj']
      refine Prod.ext ?_ ?_
      · show m + δ + δ' - m = m + τ + δ + δ' - (m + τ)
        abel
      · show ((ρ + j' : ℕ) : ℤ) - ((ρ + j : ℕ) : ℤ) = ((ρ' + j' : ℕ) : ℤ) - ((ρ' + j : ℕ) : ℤ)
        push_cast; ring
    by_cases hsec : surf d (m + δ + δ') = B.sec
    · have hf := hflip _ hp4 hsec j' (by omega) (by omega)
      rw [← hpos] at hf
      rw [hf, hs, hval]
      simp only [hc3]
    · have hsec' : ¬ surf d' (m' + δ + δ') = B.sec := by rw [← hs]; exact hsec
      simp [hsec, hsec']
  -- the logical effect
  have hlg : lgI d T B (.inr ρ s (m + δ) lk o) = lgI d' T' B (.inr ρ' s (m' + δ) lk o) := by
    rw [hc']
    apply lgI_inr_transfer hA5
    intro δ'' hδ''
    have := h.logw (m + δ + δ'') (by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega)
    rw [this, show m + δ + δ'' + (m' - m) = m + δ + τ + δ'' by rw [hτ]; abel]
  simp only [keyF, keyI, hhit, hoth, hlg, wI]

theorem keyF_fin_transfer {d d' T T' : ℕ} {B : Basis} {m m' : Pos} {r r' : ℕ} (h : DetMatch d d' T T' B m m' r r')
    (hrT : r = T) (hrT' : r' = T') (δ : Pos) (hδ : δ ∈ diag4) (hq : surf d (m + δ) = .data) :
    keyF d T B m r (.fin (m + δ)) = keyF d' T' B m' r' (.fin (m' + δ)) := by
  have hδb := mem_diag4 hδ
  set τ := m' - m with hτ
  have hmτ : m + τ = m' := by rw [hτ]; abel
  have hqτ : m + δ + τ = m' + δ := by rw [← hmτ]; abel
  have hsurf : ∀ p : Pos, near m 9 p → surf d p = surf d' (p + τ) := fun p hp => h.agree p hp
  have hAgree1 : ∀ p : Pos, near m 8 p → AgreeOn (surf d) ((surf d').shift τ) p 1 := fun p hp x hx =>
    h.agree x (by unfold near at *; omega)
  have hhit : flipsI d T B (.fin (m + δ)) m r = flipsI d' T' B (.fin (m' + δ)) m' r' := by
    rw [hrT, hrT']
    have := flipsI_fin_transfer (d := d) (d' := d') (B := B) (τ := τ) h.hT h.hT' (m + δ) m
      (hAgree1 m (by unfold near; omega))
    rw [hqτ, hmτ] at this
    exact this
  have hoth : othersI d T B m r (.fin (m + δ)) = othersI d' T' B m' r' (.fin (m' + δ)) := by
    simp only [othersI]
    apply filterMap_congr'
    intro δ' hδ'
    have hδ'b := mem_diag4 hδ'
    have hp : near m 8 (m + δ + δ') := by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega
    have hpos : m + δ + δ' + τ = m' + δ + δ' := by rw [← hqτ]; abel
    have hf := flipsI_fin_transfer (d := d) (d' := d') (B := B) (τ := τ) h.hT h.hT' (m + δ) (m + δ + δ')
      (hAgree1 _ hp)
    rw [hqτ, hpos] at hf
    have hs : surf d (m + δ + δ') = surf d' (m' + δ + δ') := by rw [hsurf _ (by unfold near at *; omega), hpos]
    have hc3 : (m + δ + δ' = m ∧ T = r) ↔ (m' + δ + δ' = m' ∧ T' = r') := by
      rw [← hpos, ← hmτ]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨add_right_cancel h1, by omega⟩
    have hval : ((m + δ + δ' - m, (T : ℤ) - (r : ℤ)) : Pos × ℤ) = (m' + δ + δ' - m', (T' : ℤ) - (r' : ℤ)) := by
      refine Prod.ext ?_ ?_
      · show m + δ + δ' - m = m' + δ + δ' - m'
        rw [← hmτ]; abel
      · show (T : ℤ) - (r : ℤ) = (T' : ℤ) - (r' : ℤ)
        rw [hrT, hrT']; ring
    rw [hf, hs, hval]
    simp only [hc3]
  have hlg : lgI d T B (.fin (m + δ)) = lgI d' T' B (.fin (m' + δ)) := by
    rw [← hqτ]
    apply lgI_fin_transfer hq (by rw [← hsurf _ (by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega)]; exact hq)
    intro δ'' hδ''
    have := h.logw (m + δ + δ'') (by unfold near; simp only [Prod.fst_add, Prod.snd_add]; omega)
    rw [this, show m + δ + δ'' + (m' - m) = m + δ + τ + δ'' by rw [hτ]; abel]
  simp only [keyF, keyI, hhit, hoth, hlg, wI]

end QEC.Circ
