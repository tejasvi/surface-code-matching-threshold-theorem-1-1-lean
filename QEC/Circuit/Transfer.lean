module

public import QEC.Circuit.TypeLocal

@[expose] public section

/-!
# Transfer of single-outcome data between layouts that agree near the fault

If `L` agrees with `L'` translated by `τ` on the ball `B(c, 5)`, an outcome at `c` in `L` and the same outcome at
`c + τ` in `L'` have translated frames during the rest of the round (`runSteps_transfer`), hence the same round-`ρ`
flips `a` and parities `b` at corresponding points (`out0_transfer`, `bPar_transfer`), hence the same detector
changes (`detFlipIn_transfer`).
-/

namespace QEC.Circ

theorem shift_apply (L : Layout) (τ p : Pos) : L.shift τ p = L (p + τ) := rfl

theorem pauliAt_shift (c τ : Pos) (a : ℕ) : (pauliAt (c + τ) a).shift τ = pauliAt c a := by
  ext p <;> simp [pauliAt, Frame.shift]

theorem Frame.add_shift (F G : Frame) (τ : Pos) : (Frame.add F G).shift τ = Frame.add (F.shift τ) (G.shift τ) := rfl

theorem zero_shift (τ : Pos) : Frame.zero.shift τ = Frame.zero := rfl

/-- The frame of an outcome depends only on the kind of its point. -/
theorem faultFrame_transfer {L L' : Layout} {τ c : Pos} (hc : L c = L' (c + τ)) (B : Basis) (s : ℕ) (lk : LocKind)
    (o : ℕ) : faultFrame L B s c lk o = (faultFrame L' B s (c + τ) lk o).shift τ := by
  cases lk with
  | prep =>
    simp only [faultFrame, hc]
    split_ifs
    · cases B <;> exact (pauliAt_shift c τ _).symm
    · exact (pauliAt_shift c τ _).symm
  | idle => exact (pauliAt_shift c τ _).symm
  | had => exact (pauliAt_shift c τ _).symm
  | cx =>
    simp only [faultFrame, hc]
    split_ifs
    · have e : c + τ + dX (s - 2) = (c + dX (s - 2)) + τ := by abel
      rw [Frame.add_shift, e, pauliAt_shift (c + dX (s - 2)) τ, pauliAt_shift c τ]
    · have e : c + τ + dZ (s - 2) = (c + dZ (s - 2)) + τ := by abel
      rw [Frame.add_shift, e, pauliAt_shift (c + dZ (s - 2)) τ, pauliAt_shift c τ]
  | meas => rfl

theorem pauliAt_supp (c : Pos) (a : ℕ) (j : ℤ) (hj : 0 ≤ j) : SuppIn (pauliAt c a) c j := by
  intro p hp
  have : p ≠ c := fun h => hp (by subst h; unfold near; omega)
  simp [pauliAt, this]

theorem add_supp {F G : Frame} {c : Pos} {j : ℤ} (hF : SuppIn F c j) (hG : SuppIn G c j) :
    SuppIn (Frame.add F G) c j := by
  intro p hp
  simp [Frame.add, (hF p hp).1, (hF p hp).2, (hG p hp).1, (hG p hp).2]

theorem pauliAt_supp_near (c q : Pos) (a : ℕ) (hq : near c 1 q) : SuppIn (pauliAt q a) c 1 := by
  intro p hp
  have : p ≠ q := fun h => hp (h ▸ hq)
  simp [pauliAt, this]

theorem near_self_add_dX (c : Pos) (k : ℕ) : near c 1 (c + dX k) := by
  have := dX_bound k
  simp only [near, Prod.fst_add, Prod.snd_add]
  omega

theorem near_self_add_dZ (c : Pos) (k : ℕ) : near c 1 (c + dZ k) := by
  have := dZ_bound k
  simp only [near, Prod.fst_add, Prod.snd_add]
  omega

theorem faultFrame_supp (L : Layout) (B : Basis) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) :
    SuppIn (faultFrame L B s c lk o) c 1 := by
  have h0 : ∀ a, SuppIn (pauliAt c a) c 1 := fun a => pauliAt_supp c a 1 (by norm_num)
  cases lk with
  | prep => simp only [faultFrame]; split_ifs <;> [cases B <;> exact h0 _; exact h0 _]
  | idle => exact h0 _
  | had => exact h0 _
  | cx =>
    simp only [faultFrame]
    split_ifs
    · exact add_supp (h0 _) (pauliAt_supp_near c _ _ (near_self_add_dX c _))
    · exact add_supp (pauliAt_supp_near c _ _ (near_self_add_dZ c _)) (h0 _)
  | meas => intro p _; exact ⟨rfl, rfl⟩

/-- **Transfer of the frame during the rest of the round.** -/
theorem runSteps_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 5) (B : Basis) (s n : ℕ)
    (lk : LocKind) (o : ℕ) :
    runSteps L false (s + 1) n (faultFrame L B s c lk o) =
      (runSteps L' false (s + 1) n (faultFrame L' B s (c + τ) lk o)).shift τ := by
  have hc : L c = L' (c + τ) := hA c (by unfold near; omega)
  rw [faultFrame_transfer hc, ← runSteps_shift]
  have hsupp : SuppIn ((faultFrame L' B s (c + τ) lk o).shift τ) c 1 := by
    rw [← faultFrame_transfer hc]; exact faultFrame_supp L B s c lk o
  have hagree := runSteps_agree (L₁ := L) (L₂ := L'.shift τ) (c := c) false n (s + 1) 1 _ hsupp
    (hA.mono (by have := cxCount_le (s + 1) n; omega))
  exact hagree.1

theorem out0_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 5) (B : Basis) (ρ ρ' s : ℕ)
    (lk : LocKind) (o : ℕ) (p : Pos) :
    (faultEvent L B ρ s c lk o).out0 L p = (faultEvent L' B ρ' s (c + τ) lk o).out0 L' (p + τ) := by
  simp only [Event.out0, faultEvent]
  rw [runSteps_transfer hA B s (6 - s) lk o]
  simp only [Frame.shift]
  congr 2
  simp

theorem endF0_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 5) (B : Basis) (ρ ρ' s : ℕ)
    (lk : LocKind) (o : ℕ) :
    (faultEvent L B ρ s c lk o).endF L 0 = ((faultEvent L' B ρ' s (c + τ) lk o).endF L' 0).shift τ := by
  simp only [Event.endF, faultEvent]
  exact runSteps_transfer hA B s (7 - s) lk o

theorem nPar_transfer {L L' : Layout} {τ p : Pos} (hA : AgreeOn L (L'.shift τ) p 1) (f f' : Pos → Bool)
    (hf : ∀ q, near p 1 q → f q = f' (q + τ)) : nPar L f p = nPar L' f' (p + τ) := by
  simp only [nPar, accZ]
  have key : ∀ k, (decide (L (p + dZ k) = .data) && f (p + dZ k)) =
      (decide (L' (p + τ + dZ k) = .data) && f' (p + τ + dZ k)) := by
    intro k
    have hq : near p 1 (p + dZ k) := near_self_add_dZ p k
    have e : p + dZ k + τ = p + τ + dZ k := by abel
    rw [hA _ hq, hf _ hq, shift_apply, e]
  rw [key 0, key 1, key 2, key 3]

theorem comp_shift (B : Basis) (F : Frame) (τ q : Pos) : B.comp (F.shift τ) q = B.comp F (q + τ) := by
  cases B <;> rfl

theorem bPar_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 5) (B : Basis) (ρ ρ' s : ℕ)
    (lk : LocKind) (o : ℕ) (p : Pos) (hp : near c 4 p) :
    (faultEvent L B ρ s c lk o).bPar L B p = (faultEvent L' B ρ' s (c + τ) lk o).bPar L' B (p + τ) := by
  simp only [Event.bPar]
  rw [endF0_transfer hA B ρ ρ' s lk o]
  apply nPar_transfer
  · intro q hq
    exact hA q (by unfold near at *; omega)
  · intro q _
    exact comp_shift B _ τ q

/-- **Transfer of detector changes.** -/
theorem detFlipIn_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 5) (B : Basis)
    {T T' ρ ρ' : ℕ} (hρ : ρ < T) (hρ' : ρ' < T') (s : ℕ) (lk : LocKind) (o : ℕ) (p : Pos) (hp : near c 4 p)
    (hsec : L p = B.sec) (j : ℕ) (hj : ρ + j ≤ T) (hj' : ρ' + j ≤ T') :
    detFlipIn L B T ρ s c lk o p (ρ + j) = detFlipIn L' B T' ρ' s (c + τ) lk o (p + τ) (ρ' + j) := by
  have hsec' : L' (p + τ) = B.sec := by
    have := hA p (by unfold near at *; omega)
    rw [shift_apply] at this
    rw [← this, hsec]
  rw [detFlipIn_eq L B T ρ s hρ c lk o p hsec _ hj, detFlipIn_eq L' B T' ρ' s hρ' _ lk o _ hsec' _ hj']
  simp only [Nat.add_eq_left, Nat.add_left_cancel_iff]
  rw [out0_transfer hA B ρ ρ' s lk o p, bPar_transfer hA B ρ ρ' s lk o p hp]

/-- **Transfer of the noise locations.** -/
theorem locAt_transfer {L L' : Layout} {τ c : Pos} (hA : AgreeOn L (L'.shift τ) c 1) {ρ ρ' : ℕ}
    (hρ : ρ = 0 ↔ ρ' = 0) (s : ℕ) : locAt L ρ s c = locAt L' ρ' s (c + τ) := by
  have h0 : L c = L' (c + τ) := hA c (by unfold near; omega)
  have hX : ∀ k, L (c + dX k) = L' (c + τ + dX k) := fun k => by
    rw [hA _ (near_self_add_dX c k), shift_apply]; congr 1; abel
  have hZ : ∀ k, L (c + dZ k) = L' (c + τ + dZ k) := fun k => by
    rw [hA _ (near_self_add_dZ c k), shift_apply]; congr 1; abel
  have hX' : ∀ k, L (c - dX k) = L' (c + τ - dX k) := fun k => by
    have := dX_bound k
    rw [hA _ (by simp only [near, Prod.fst_sub, Prod.snd_sub]; omega), shift_apply]; congr 1; abel
  have hZ' : ∀ k, L (c - dZ k) = L' (c + τ - dZ k) := fun k => by
    have := dZ_bound k
    rw [hA _ (by simp only [near, Prod.fst_sub, Prod.snd_sub]; omega), shift_apply]; congr 1; abel
  unfold locAt
  simp only [h0, hX, hZ, hX', hZ', hρ]

/-! ## The logical effect is local -/

/-- Offsets `[-5, 5]²`. -/
def offs5 : List Pos :=
  ((List.range 11).flatMap fun (i : ℕ) => (List.range 11).map fun (j : ℕ) => (((i : ℤ) - 5), ((j : ℤ) - 5)))

theorem offs5_nodup : offs5.Nodup := by decide

theorem mem_offs5 {δ : Pos} : δ ∈ offs5 ↔ (-5 ≤ δ.1 ∧ δ.1 ≤ 5 ∧ -5 ≤ δ.2 ∧ δ.2 ≤ 5) := by
  constructor
  · intro h
    unfold offs5 at h
    rw [List.mem_flatMap] at h
    obtain ⟨i, hi, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    rw [List.mem_range] at hi hj
    simp only
    omega
  · intro h
    unfold offs5
    rw [List.mem_flatMap]
    refine ⟨(δ.1 + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(δ.2 + 5).toNat, List.mem_range.mpr (by omega), ?_⟩
    have h1 : (((δ.1 + 5).toNat : ℕ) : ℤ) = δ.1 + 5 := Int.toNat_of_nonneg (by omega)
    have h2 : (((δ.2 + 5).toNat : ℕ) : ℤ) = δ.2 + 5 := Int.toNat_of_nonneg (by omega)
    ext
    · simp only [h1]; ring
    · simp only [h2]; ring

/-- The logical row (basis `Z`: `y = 1`) or column (basis `X`: `x = 1`). -/
def logRow : Basis → Pos → Prop
  | .Z, p => p.2 = 1
  | .X, p => p.1 = 1

instance (B : Basis) : DecidablePred (logRow B) := fun p => by cases B <;> unfold logRow <;> infer_instance

theorem foldl_xor_count {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (b : Bool), (l.map f).foldl xor b = xor b (decide (Odd (l.countP f)))
  | [], b => by simp
  | a :: l, b => by
    rw [List.map_cons, List.foldl_cons, foldl_xor_count f l, List.countP_cons]
    by_cases hf : f a = true
    · simp only [hf, if_true, Nat.odd_add_one, decide_not]
      cases b <;> cases decide (Odd (l.countP f)) <;> rfl
    · have hf' : f a = false := by simpa using hf
      simp only [hf', add_zero, Bool.false_eq_true, if_false]
      cases b <;> rfl

theorem logPts_nodup (d : ℕ) (B : Basis) : (logPts d B).Nodup := by
  cases B <;> simp only [logPts] <;> apply List.Nodup.map _ List.nodup_range <;> intro a b h <;>
    simp only [Prod.mk.injEq] at h <;> omega

theorem mem_logPts {d : ℕ} {B : Basis} {p : Pos} (hp : surf d p = .data) : p ∈ logPts d B ↔ logRow B p := by
  have hD : IsData d p := by
    unfold surf at hp
    split_ifs at hp <;> first | assumption | (simp at hp)
  unfold IsData at hD
  cases B with
  | Z =>
    simp only [logPts, List.mem_map, List.mem_range, logRow]
    constructor
    · rintro ⟨i, -, rfl⟩; rfl
    · intro h
      refine ⟨(p.1 / 2).toNat, by omega, ?_⟩
      ext <;> simp <;> omega
  | X =>
    simp only [logPts, List.mem_map, List.mem_range, logRow]
    constructor
    · rintro ⟨i, -, rfl⟩; rfl
    · intro h
      refine ⟨(p.2 / 2).toNat, by omega, ?_⟩
      ext <;> simp <;> omega

theorem logPts_data (d : ℕ) (B : Basis) (p : Pos) (hp : p ∈ logPts d B) : surf d p = .data := by
  have : IsData d p := by
    cases B <;> simp only [logPts, List.mem_map, List.mem_range] at hp <;> obtain ⟨i, hi, rfl⟩ := hp <;>
      unfold IsData <;> simp <;> omega
  simp [surf, this]

/-- **The logical parity in a window.** If `f` vanishes outside `B(c, 5)` and off the data qubits, its parity over
the logical row is its parity over the logical points of the window. -/
theorem logPar_local (d : ℕ) (B : Basis) (c : Pos) (f : Pos → Bool)
    (hf : ∀ p, f p = true → near c 5 p ∧ surf d p = .data) :
    logPar d B f = decide (Odd (offs5.countP (fun δ => decide (logRow B (c + δ)) && f (c + δ)))) := by
  classical
  unfold logPar
  rw [foldl_xor_count, Bool.false_xor]
  congr 2
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((logPts_nodup d B).filter _),
    ← List.toFinset_card_of_nodup ((offs5_nodup).filter _)]
  apply Finset.card_bij (fun p _ => p - c)
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter] at hp ⊢
    obtain ⟨hmem, hfp⟩ := hp
    obtain ⟨hnear, hdata⟩ := hf p hfp
    refine ⟨mem_offs5.mpr ?_, ?_⟩
    · unfold near at hnear
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    · rw [add_sub_cancel, hfp, Bool.and_true]
      exact decide_eq_true ((mem_logPts hdata).mp hmem)
  · intro p _ q _ h
    exact sub_left_inj.mp h
  · intro δ hδ
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hδ
    obtain ⟨-, hrow, hfδ⟩ := hδ
    refine ⟨c + δ, ?_, by abel⟩
    simp only [List.mem_toFinset, List.mem_filter]
    exact ⟨(mem_logPts (hf _ hfδ).2).mpr hrow, hfδ⟩

end QEC.Circ
