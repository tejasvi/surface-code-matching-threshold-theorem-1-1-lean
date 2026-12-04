module

public import QEC.Circuit.Bits

@[expose] public section

/-!
# Signatures of single outcomes by bit masks

For a layout whose qubits lie in the inner box, `sigMasks` computes the outcome flips of round `ρ` (`A`) and the
changes `a ⊕ b` of the next layer, as masks over the sector measure qubits. `sigMasks_correct` relates them to the
frame semantics (`Event.out0`, `Event.bPar`), hence by `detFlipIn_eq` to the detector values.
-/

namespace QEC.Circ

/-- The masks of Pauli code `a` at `c`. -/
def pauliMask (W : ℕ) (c : Pos) (a : ℕ) : ℕ × ℕ :=
  (if pX a then 2 ^ idx W c else 0, if pZ a then 2 ^ idx W c else 0)

/-- Sum of mask pairs. -/
def addMask (F G : ℕ × ℕ) : ℕ × ℕ := (F.1 ^^^ G.1, F.2 ^^^ G.2)

/-- The masks of the frame of an outcome (as `faultFrame`). -/
def faultMask (L : Layout) (W : ℕ) (B : Basis) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : ℕ × ℕ :=
  match lk with
  | .prep => if L c = .data then (match B with | .Z => pauliMask W c 1 | .X => pauliMask W c 3)
      else pauliMask W c 1
  | .idle => pauliMask W c (o + 1)
  | .had => pauliMask W c (o + 1)
  | .cx =>
    if L c = .mx then addMask (pauliMask W c ((o + 1) / 4)) (pauliMask W (c + dX (s - 2)) ((o + 1) % 4))
    else addMask (pauliMask W (c + dZ (s - 2)) ((o + 1) / 4)) (pauliMask W c ((o + 1) % 4))
  | .meas => (0, 0)

theorem testBit_two_pow_idx (W : ℕ) {c p : Pos} (hc : inBox W c) (hp : inBox W p) :
    (2 ^ idx W c).testBit (idx W p) = decide (p = c) := by
  rw [Nat.testBit_two_pow]
  by_cases h : p = c
  · simp [h]
  · have : idx W c ≠ idx W p := fun h' => h (idx_inj W hp hc h'.symm)
    simp [this, h]

theorem decodeF_pauliMask (W : ℕ) (c : Pos) (hc : inBox W c) (a : ℕ) :
    decodeF W (pauliMask W c a) = pauliAt c a := by
  ext p
  · by_cases hp : inBox W p
    · simp only [decodeF, pauliMask, pauliAt, hp, decide_true, Bool.true_and]
      split_ifs with h
      · rw [testBit_two_pow_idx W hc hp, h, Bool.and_true]
      · simp [Bool.not_eq_true] at h
        simp [h]
    · have : p ≠ c := fun h => hp (h ▸ hc)
      simp [decodeF, pauliAt, hp, this]
  · by_cases hp : inBox W p
    · simp only [decodeF, pauliMask, pauliAt, hp, decide_true, Bool.true_and]
      split_ifs with h
      · rw [testBit_two_pow_idx W hc hp, h, Bool.and_true]
      · simp [Bool.not_eq_true] at h
        simp [h]
    · have : p ≠ c := fun h => hp (h ▸ hc)
      simp [decodeF, pauliAt, hp, this]

theorem decodeF_addMask (W : ℕ) (F G : ℕ × ℕ) :
    decodeF W (addMask F G) = Frame.add (decodeF W F) (decodeF W G) := by
  ext p
  · simp only [decodeF, addMask, Frame.add, Nat.testBit_xor]
    by_cases hp : inBox W p <;> simp [hp]
  · simp only [decodeF, addMask, Frame.add, Nat.testBit_xor]
    by_cases hp : inBox W p <;> simp [hp]

theorem decodeF_zero (W : ℕ) : decodeF W (0, 0) = Frame.zero := by
  ext p <;> simp [decodeF, Frame.zero]

theorem decodeF_faultMask (L : Layout) (W : ℕ) (B : Basis) (s : ℕ) (c : Pos) (hc : inner W c) (lk : LocKind)
    (o : ℕ) : decodeF W (faultMask L W B s c lk o) = faultFrame L B s c lk o := by
  have hcb := inner_inBox hc
  have h1 : inBox W (c + dX (s - 2)) := by
    have := inBox_of_near hc (near_sub c _ (dX_neg_bound (s - 2)))
    rwa [sub_neg_eq_add] at this
  have h2 : inBox W (c + dZ (s - 2)) := by
    have := inBox_of_near hc (near_sub c _ (dZ_neg_bound (s - 2)))
    rwa [sub_neg_eq_add] at this
  cases lk with
  | prep =>
    simp only [faultMask, faultFrame]
    split_ifs
    · cases B <;> exact decodeF_pauliMask W c hcb _
    · exact decodeF_pauliMask W c hcb _
  | idle => exact decodeF_pauliMask W c hcb _
  | had => exact decodeF_pauliMask W c hcb _
  | cx =>
    simp only [faultMask, faultFrame]
    split_ifs
    · rw [decodeF_addMask, decodeF_pauliMask W c hcb, decodeF_pauliMask W _ h1]
    · rw [decodeF_addMask, decodeF_pauliMask W _ h2, decodeF_pauliMask W c hcb]
  | meas => exact decodeF_zero W

/-- Parity over the data neighbours, on masks (the bit of `m` is the parity of `E` over `N(m)`). -/
def parMask (M : Masks) (E : ℕ) : ℕ :=
  sh M.W (E &&& M.md) (-(dZ 0)) ^^^ sh M.W (E &&& M.md) (-(dZ 1)) ^^^ sh M.W (E &&& M.md) (-(dZ 2)) ^^^
    sh M.W (E &&& M.md) (-(dZ 3))

theorem testBit_parMask (L : Layout) (W : ℕ) (E : ℕ) (m : Pos) (hm : inner W m) :
    (parMask (masksOf L W) E).testBit (idx W m) =
      nPar L (fun p => decide (inBox W p) && E.testBit (idx W p)) m := by
  have hb : ∀ j, inBox W (m + dZ j) := fun j => by
    have := inBox_of_near hm (near_sub m _ (dZ_neg_bound j))
    rwa [sub_neg_eq_add] at this
  simp only [parMask, masksOf, Nat.testBit_xor, testBit_sh W _ _ (dZ_neg_bound _) m hm, sub_neg_eq_add,
    Nat.testBit_and, testBit_kmask L W _ _ (hb _), nPar, accZ, hb, decide_true, Bool.true_and]
  generalize E.testBit (idx W (m + dZ 0)) = a0
  generalize E.testBit (idx W (m + dZ 1)) = a1
  generalize E.testBit (idx W (m + dZ 2)) = a2
  generalize E.testBit (idx W (m + dZ 3)) = a3
  generalize decide (L (m + dZ 0) = .data) = g0
  generalize decide (L (m + dZ 1) = .data) = g1
  generalize decide (L (m + dZ 2) = .data) = g2
  generalize decide (L (m + dZ 3) = .data) = g3
  revert a0 a1 a2 a3 g0 g1 g2 g3
  decide

/-- The masks of the round-`ρ` outcome flips `a` and of `a ⊕ b`, restricted to the sector mask `msec`. -/
def sigMasks (M : Masks) (msec : ℕ) (B : Basis) (s : ℕ) (F0 : ℕ × ℕ) (flip : ℕ) : ℕ × ℕ :=
  let A := ((if s < 7 then (brun M (s + 1) (6 - s) F0).1 else 0) ^^^ flip) &&& msec
  let E := match B with
    | .Z => (brun M (s + 1) (7 - s) F0).1
    | .X => (brun M (s + 1) (7 - s) F0).2
  (A, A ^^^ (parMask M E &&& msec))

/-- The mask of the measurement flip of an outcome. -/
def flipMask (W : ℕ) (c : Pos) (lk : LocKind) : ℕ := if lk = .meas then 2 ^ idx W c else 0

/-- The signature masks of an outcome. -/
def outSig (L : Layout) (W : ℕ) (B : Basis) (s : ℕ) (c : Pos) (lk : LocKind) (o : ℕ) : ℕ × ℕ :=
  sigMasks (masksOf L W) (kmask L W B.sec) B s (faultMask L W B s c lk o) (flipMask W c lk)

theorem Basis.comp_decodeF (B : Basis) (W : ℕ) (F : ℕ × ℕ) :
    B.comp (decodeF W F) = fun p => decide (inBox W p) && (match B with | .Z => F.1 | .X => F.2).testBit (idx W p) := by
  cases B <;> rfl

/-- **Correctness of the signature masks.** -/
theorem outSig_correct (L : Layout) (W : ℕ) (hL : SuppBox L W) (B : Basis) (ρ s : ℕ) (c : Pos) (hc : inner W c)
    (lk : LocKind) (o : ℕ) (m : Pos) (hm : inner W m) (hsec : L m = B.sec) :
    (outSig L W B s c lk o).1.testBit (idx W m) = (faultEvent L B ρ s c lk o).out0 L m ∧
    (outSig L W B s c lk o).2.testBit (idx W m) =
      xor ((faultEvent L B ρ s c lk o).out0 L m) ((faultEvent L B ρ s c lk o).bPar L B m) := by
  have hmb := inner_inBox hm
  have hF0 := decodeF_faultMask L W B s c hc lk o
  have hsecbit : (kmask L W B.sec).testBit (idx W m) = true := by
    rw [testBit_kmask L W _ m hmb]; simp [hsec]
  have hflip : (flipMask W c lk).testBit (idx W m) = (decide (lk = .meas) && decide (m = c)) := by
    unfold flipMask
    split_ifs with h
    · rw [testBit_two_pow_idx W (inner_inBox hc) hmb]; simp [h]
    · simp [h]
  have h1 : (if s < 7 then (brun (masksOf L W) (s + 1) (6 - s) (faultMask L W B s c lk o)).1 else 0).testBit
      (idx W m) = (if s < 7 then (runSteps L false (s + 1) (6 - s) (faultFrame L B s c lk o)).x m else false) := by
    split_ifs with hs
    · rw [← hF0, brun_bridge L W hL]
      simp [decodeF, hmb]
    · simp
  have hA : (outSig L W B s c lk o).1.testBit (idx W m) = (faultEvent L B ρ s c lk o).out0 L m := by
    simp only [outSig, sigMasks, Nat.testBit_and, Nat.testBit_xor, hsecbit, Bool.and_true, hflip, h1]
    rfl
  refine ⟨hA, ?_⟩
  simp only [outSig, sigMasks] at hA ⊢
  rw [Nat.testBit_xor, hA, Nat.testBit_and, hsecbit, Bool.and_true]
  congr 1
  rw [testBit_parMask L W _ m hm]
  simp only [Event.bPar, Event.endF, faultEvent]
  rw [← hF0, brun_bridge L W hL, Basis.comp_decodeF]

end QEC.Circ
