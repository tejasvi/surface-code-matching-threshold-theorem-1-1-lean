module

public import QEC.Circuit.Fault

@[expose] public section

/-!
# Bit-mask implementation of one round (for computation)

A box of width `W` contains the points `(x, y)` with `-1 ≤ x, y ≤ W - 2`; point `p` has index
`(x+1) + W (y+1)`. A frame supported in the box is a pair of natural numbers (bit masks). For a layout whose qubits
lie in the inner box (`0 ≤ x, y ≤ W - 3`), the CX layers, `H` layers and resets are `xor`/`and`/shifts of masks
(`bcx`, `bh`, `breset`), and `brun_bridge` shows that they agree with `runSteps`.
-/

namespace QEC.Circ

/-- `maskOf f n` has bit `i` equal to `f i` for `i < n` and no other bits. -/
def maskOf (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.bit (f 0) (maskOf (fun i => f (i + 1)) n)

theorem testBit_maskOf : ∀ (n : ℕ) (f : ℕ → Bool) (i : ℕ), (maskOf f n).testBit i = (decide (i < n) && f i)
  | 0, f, i => by simp [maskOf]
  | n + 1, f, 0 => by simp [maskOf, Nat.testBit_bit_zero]
  | n + 1, f, i + 1 => by
    rw [maskOf, Nat.testBit_bit_succ, testBit_maskOf n]
    simp

/-- Points of the box of width `W`. -/
def inBox (W : ℕ) (p : Pos) : Prop := -1 ≤ p.1 ∧ p.1 ≤ (W : ℤ) - 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ (W : ℤ) - 2

instance (W : ℕ) : DecidablePred (inBox W) := fun p => by unfold inBox; infer_instance

/-- Points of the inner box. -/
def inner (W : ℕ) (p : Pos) : Prop := 0 ≤ p.1 ∧ p.1 ≤ (W : ℤ) - 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ (W : ℤ) - 3

/-- The index of a point. -/
def idx (W : ℕ) (p : Pos) : ℕ := ((p.1 + 1) + W * (p.2 + 1)).toNat

/-- The point of an index. -/
def posOf (W : ℕ) (i : ℕ) : Pos := (((i % W : ℕ) : ℤ) - 1, ((i / W : ℕ) : ℤ) - 1)

theorem idx_cast (W : ℕ) (p : Pos) (hp : inBox W p) : (idx W p : ℤ) = (p.1 + 1) + W * (p.2 + 1) := by
  unfold idx
  rw [Int.toNat_of_nonneg]
  obtain ⟨h1, -, h3, -⟩ := hp
  have : (0 : ℤ) ≤ W * (p.2 + 1) := mul_nonneg (by positivity) (by omega)
  omega

theorem posOf_idx (W : ℕ) (p : Pos) (hp : inBox W p) : posOf W (idx W p) = p := by
  have hc := idx_cast W p hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = p.1 + 1 := ⟨(p.1 + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = p.2 + 1 := ⟨(p.2 + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hi : idx W p = a + W * b := by
    have : (idx W p : ℤ) = ((a + W * b : ℕ) : ℤ) := by rw [hc]; push_cast; rw [ha, hb]
    exact_mod_cast this
  have haW : a < W := by omega
  unfold posOf
  rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haW, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt haW, zero_add, ha, hb]
  ext <;> simp

theorem idx_lt (W : ℕ) (p : Pos) (hp : inBox W p) : idx W p < W * W := by
  have hc := idx_cast W p hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have : (idx W p : ℤ) < W * W := by
    rw [hc]
    nlinarith
  exact_mod_cast this

theorem idx_inj (W : ℕ) {p q : Pos} (hp : inBox W p) (hq : inBox W q) (h : idx W p = idx W q) : p = q := by
  rw [← posOf_idx W p hp, ← posOf_idx W q hq, h]

/-- The mask of the points of kind `K`. -/
def kmask (L : Layout) (W : ℕ) (K : Kind) : ℕ := maskOf (fun i => decide (L (posOf W i) = K)) (W * W)

theorem testBit_kmask (L : Layout) (W : ℕ) (K : Kind) (p : Pos) (hp : inBox W p) :
    (kmask L W K).testBit (idx W p) = decide (L p = K) := by
  rw [kmask, testBit_maskOf, posOf_idx W p hp]
  simp [idx_lt W p hp]

/-- Move every bit by the offset `δ` (the bit of `p` goes to `p + δ`). -/
def sh (W : ℕ) (M : ℕ) (δ : Pos) : ℕ :=
  if 0 ≤ δ.1 + W * δ.2 then M <<< (δ.1 + W * δ.2).toNat else M >>> (-(δ.1 + W * δ.2)).toNat

theorem testBit_sh (W : ℕ) (M : ℕ) (δ : Pos) (hδ : -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1) (p : Pos)
    (hp : inner W p) : (sh W M δ).testBit (idx W p) = M.testBit (idx W (p - δ)) := by
  obtain ⟨d1, d2, d3, d4⟩ := hδ
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hpb : inBox W p := ⟨by omega, by omega, by omega, by omega⟩
  have hqb : inBox W (p - δ) := by
    simp only [inBox, Prod.fst_sub, Prod.snd_sub]
    omega
  have hcp := idx_cast W p hpb
  have hcq := idx_cast W (p - δ) hqb
  simp only [Prod.fst_sub, Prod.snd_sub] at hcq
  have key : (idx W (p - δ) : ℤ) = idx W p - (δ.1 + W * δ.2) := by rw [hcq, hcp]; ring
  unfold sh
  split_ifs with hs
  · rw [Nat.testBit_shiftLeft]
    have h0 : ((δ.1 + W * δ.2).toNat : ℤ) = δ.1 + W * δ.2 := Int.toNat_of_nonneg hs
    have hge : (δ.1 + W * δ.2).toNat ≤ idx W p := by
      have : (0 : ℤ) ≤ idx W (p - δ) := by positivity
      omega
    have heq : idx W p - (δ.1 + W * δ.2).toNat = idx W (p - δ) := by omega
    simp [hge, heq]
  · rw [Nat.testBit_shiftRight]
    have h0 : ((-(δ.1 + W * δ.2)).toNat : ℤ) = -(δ.1 + W * δ.2) := Int.toNat_of_nonneg (by omega)
    have heq : (-(δ.1 + W * δ.2)).toNat + idx W p = idx W (p - δ) := by omega
    rw [heq]

/-- The masks of a layout in a box of width `W`. -/
structure Masks where
  W : ℕ
  md : ℕ
  mx : ℕ
  mz : ℕ

/-- The masks of `L`. -/
def masksOf (L : Layout) (W : ℕ) : Masks := ⟨W, kmask L W .data, kmask L W .mx, kmask L W .mz⟩

/-- CX layer `k` on masks. -/
def bcx (M : Masks) (k : ℕ) (F : ℕ × ℕ) : ℕ × ℕ :=
  (F.1 ^^^ (M.md &&& sh M.W (F.1 &&& M.mx) (dX k)) ^^^ (M.mz &&& sh M.W (F.1 &&& M.md) (-(dZ k))),
   F.2 ^^^ (M.mx &&& sh M.W (F.2 &&& M.md) (-(dX k))) ^^^ (M.md &&& sh M.W (F.2 &&& M.mz) (dZ k)))

/-- `H` on X-type measure qubits, on masks. -/
def bh (M : Masks) (F : ℕ × ℕ) : ℕ × ℕ :=
  (F.1 ^^^ ((F.1 ^^^ F.2) &&& M.mx), F.2 ^^^ ((F.1 ^^^ F.2) &&& M.mx))

/-- Reset of the measure qubits, on masks. -/
def breset (M : Masks) (F : ℕ × ℕ) : ℕ × ℕ :=
  (F.1 ^^^ (F.1 &&& (M.mx ||| M.mz)), F.2 ^^^ (F.2 &&& (M.mx ||| M.mz)))

/-- Step `i` of a round (round `≥ 1`), on masks. -/
def bstep (M : Masks) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0 => breset M
  | 1 => bh M
  | 2 => bcx M 0
  | 3 => bcx M 1
  | 4 => bcx M 2
  | 5 => bcx M 3
  | 6 => bh M
  | _ => id

/-- Steps `i, …, i+n-1`, on masks. -/
def brun (M : Masks) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | _, 0, F => F
  | i, n + 1, F => brun M (i + 1) n (bstep M i F)

/-- The frame of a pair of masks. -/
def decodeF (W : ℕ) (F : ℕ × ℕ) : Frame :=
  ⟨fun p => decide (inBox W p) && F.1.testBit (idx W p), fun p => decide (inBox W p) && F.2.testBit (idx W p)⟩

/-- The qubits of `L` lie in the inner box. -/
def SuppBox (L : Layout) (W : ℕ) : Prop := ∀ p, ¬ inner W p → L p = .none

theorem inner_inBox {W : ℕ} {p : Pos} (h : inner W p) : inBox W p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem inBox_of_near {W : ℕ} {p q : Pos} (hp : inner W p) (hq : near p 1 q) : inBox W q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold near at hq
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem near_sub (p δ : Pos) (hδ : -1 ≤ δ.1 ∧ δ.1 ≤ 1 ∧ -1 ≤ δ.2 ∧ δ.2 ≤ 1) : near p 1 (p - δ) := by
  simp only [near, Prod.fst_sub, Prod.snd_sub]
  omega

theorem dX_neg_bound (k : ℕ) : -1 ≤ (-(dX k)).1 ∧ (-(dX k)).1 ≤ 1 ∧ -1 ≤ (-(dX k)).2 ∧ (-(dX k)).2 ≤ 1 := by
  have := dX_bound k
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

theorem dZ_neg_bound (k : ℕ) : -1 ≤ (-(dZ k)).1 ∧ (-(dZ k)).1 ≤ 1 ∧ -1 ≤ (-(dZ k)).2 ∧ (-(dZ k)).2 ≤ 1 := by
  have := dZ_bound k
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

theorem bcx_bridge (L : Layout) (W : ℕ) (hL : SuppBox L W) (k : ℕ) (F : ℕ × ℕ) :
    cxLayer L k (decodeF W F) = decodeF W (bcx (masksOf L W) k F) := by
  ext p
  · by_cases hin : inner W p
    · have hb := inner_inBox hin
      have e1 := testBit_sh W (F.1 &&& kmask L W .mx) (dX k) (dX_bound k) p hin
      have e2 := testBit_sh W (F.1 &&& kmask L W .data) (-(dZ k)) (dZ_neg_bound k) p hin
      rw [sub_neg_eq_add] at e2
      have hb1 : inBox W (p - dX k) := inBox_of_near hin (near_sub p _ (dX_bound k))
      have hb2 : inBox W (p + dZ k) := by
        have := inBox_of_near hin (near_sub p _ (dZ_neg_bound k))
        rwa [sub_neg_eq_add] at this
      simp only [cxLayer, decodeF, bcx, masksOf, Nat.testBit_xor, Nat.testBit_and, e1, e2,
        testBit_kmask L W _ p hb, testBit_kmask L W _ _ hb1, testBit_kmask L W _ _ hb2, hb, hb1, hb2,
        decide_true, Bool.true_and, Bool.decide_and]
      generalize F.1.testBit (idx W p) = a0
      generalize F.1.testBit (idx W (p - dX k)) = a1
      generalize F.1.testBit (idx W (p + dZ k)) = a2
      generalize decide (L p = .data) = g1
      generalize decide (L (p - dX k) = .mx) = g2
      generalize decide (L p = .mz) = g3
      generalize decide (L (p + dZ k) = .data) = g4
      revert a0 a1 a2 g1 g2 g3 g4
      decide
    · have h0 := hL p hin
      by_cases hb : inBox W p
      · simp only [cxLayer, decodeF, bcx, masksOf, Nat.testBit_xor, Nat.testBit_and,
          testBit_kmask L W _ p hb, h0, hb]
        simp
      · simp [cxLayer, decodeF, hb, h0]
  · by_cases hin : inner W p
    · have hb := inner_inBox hin
      have e1 := testBit_sh W (F.2 &&& kmask L W .data) (-(dX k)) (dX_neg_bound k) p hin
      have e2 := testBit_sh W (F.2 &&& kmask L W .mz) (dZ k) (dZ_bound k) p hin
      rw [sub_neg_eq_add] at e1
      have hb1 : inBox W (p + dX k) := by
        have := inBox_of_near hin (near_sub p _ (dX_neg_bound k))
        rwa [sub_neg_eq_add] at this
      have hb2 : inBox W (p - dZ k) := inBox_of_near hin (near_sub p _ (dZ_bound k))
      simp only [cxLayer, decodeF, bcx, masksOf, Nat.testBit_xor, Nat.testBit_and, e1, e2,
        testBit_kmask L W _ p hb, testBit_kmask L W _ _ hb1, testBit_kmask L W _ _ hb2, hb, hb1, hb2,
        decide_true, Bool.true_and, Bool.decide_and]
      generalize F.2.testBit (idx W p) = a0
      generalize F.2.testBit (idx W (p + dX k)) = a1
      generalize F.2.testBit (idx W (p - dZ k)) = a2
      generalize decide (L p = .mx) = g1
      generalize decide (L (p + dX k) = .data) = g2
      generalize decide (L p = .data) = g3
      generalize decide (L (p - dZ k) = .mz) = g4
      revert a0 a1 a2 g1 g2 g3 g4
      decide
    · have h0 := hL p hin
      by_cases hb : inBox W p
      · simp only [cxLayer, decodeF, bcx, masksOf, Nat.testBit_xor, Nat.testBit_and,
          testBit_kmask L W _ p hb, h0, hb]
        simp
      · simp [cxLayer, decodeF, hb, h0]

theorem bh_bridge (L : Layout) (W : ℕ) (F : ℕ × ℕ) :
    hLayer L (decodeF W F) = decodeF W (bh (masksOf L W) F) := by
  ext p
  · by_cases hb : inBox W p
    · simp only [hLayer_x, decodeF, bh, masksOf, Nat.testBit_xor, Nat.testBit_and, testBit_kmask L W _ p hb, hb,
        decide_true, Bool.true_and]
      by_cases h : L p = .mx
      · simp only [h, if_true, decide_true, Bool.and_true]
        cases F.1.testBit (idx W p) <;> cases F.2.testBit (idx W p) <;> rfl
      · simp [h]
    · simp [decodeF, hb]
  · by_cases hb : inBox W p
    · simp only [hLayer_z, decodeF, bh, masksOf, Nat.testBit_xor, Nat.testBit_and, testBit_kmask L W _ p hb, hb,
        decide_true, Bool.true_and]
      by_cases h : L p = .mx
      · simp only [h, if_true, decide_true, Bool.and_true]
        cases F.1.testBit (idx W p) <;> cases F.2.testBit (idx W p) <;> rfl
      · simp [h]
    · simp [decodeF, hb]

theorem breset_bridge (L : Layout) (W : ℕ) (F : ℕ × ℕ) :
    resetLayer L false (decodeF W F) = decodeF W (breset (masksOf L W) F) := by
  ext p
  · by_cases hb : inBox W p
    · simp only [resetLayer, resetAt, decodeF, breset, masksOf, Nat.testBit_xor, Nat.testBit_and,
        Nat.testBit_or, testBit_kmask L W _ p hb, hb]
      by_cases h1 : L p = .mx <;> by_cases h2 : L p = .mz <;> simp_all
    · simp [resetLayer, decodeF, hb]
  · by_cases hb : inBox W p
    · simp only [resetLayer, resetAt, decodeF, breset, masksOf, Nat.testBit_xor, Nat.testBit_and,
        Nat.testBit_or, testBit_kmask L W _ p hb, hb]
      by_cases h1 : L p = .mx <;> by_cases h2 : L p = .mz <;> simp_all
    · simp [resetLayer, decodeF, hb]

theorem bstep_bridge (L : Layout) (W : ℕ) (hL : SuppBox L W) (i : ℕ) (F : ℕ × ℕ) :
    step L false i (decodeF W F) = decodeF W (bstep (masksOf L W) i F) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact breset_bridge L W F
  · exact bh_bridge L W F
  · exact bcx_bridge L W hL 0 F
  · exact bcx_bridge L W hL 1 F
  · exact bcx_bridge L W hL 2 F
  · exact bcx_bridge L W hL 3 F
  · exact bh_bridge L W F
  · rfl

/-- **Bridge.** Mask computation of steps `i, …, i+n-1` agrees with `runSteps` (rounds `≥ 1` or `i ≥ 1`). -/
theorem brun_bridge (L : Layout) (W : ℕ) (hL : SuppBox L W) :
    ∀ (n i : ℕ) (F : ℕ × ℕ), runSteps L false i n (decodeF W F) = decodeF W (brun (masksOf L W) i n F) := by
  intro n
  induction n with
  | zero => intro i F; rfl
  | succ n ih =>
    intro i F
    rw [runSteps_succ, bstep_bridge L W hL, ih]
    rfl

end QEC.Circ
