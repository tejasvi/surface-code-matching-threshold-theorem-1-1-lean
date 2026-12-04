module

public import QEC.Circuit.LitFacts

@[expose] public section

/-!
# The fast checker computes the signature masks of `LocalSig`
-/

namespace QEC.Circ

theorem brun_snoc (M : Masks) : ∀ (n i : ℕ) (F : ℕ × ℕ), brun M i (n + 1) F = bstep M (i + n) (brun M i n F) := by
  intro n
  induction n with
  | zero => intro i F; rfl
  | succ n ih =>
    intro i F
    rw [brun, ih (i + 1)]
    congr 1
    omega

/-- The final frame of an outcome is the frame at (S8) for steps `s ≤ 6` (step (S8) does not change it). -/
theorem brun_end (M : Masks) (s : ℕ) (hs : s ≤ 7) (F : ℕ × ℕ) :
    brun M (s + 1) (7 - s) F = if s < 7 then brun M (s + 1) (6 - s) F else F := by
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n, 7 - s = n + 1 ∧ 6 - s = n := ⟨6 - s, by omega, rfl⟩
    rw [hn.1, brun_snoc, hn.2]
    have : s + 1 + n = 7 := by omega
    rw [this]
    rfl
  · have : s = 7 := by omega
    subst this
    rfl

/-- The sector mask of the fast instance is `kmask` of the sector kind. -/
theorem msec_eq (d : ℕ) (B : Basis) (M : Masks) (hM : M = masksOf (surf d) (2 * d + 3)) :
    (fi d B M).msec = kmask (surf d) (2 * d + 3) B.sec := by
  subst hM
  cases B <;> rfl

@[simp] theorem masksOf_W (L : Layout) (W : ℕ) : (masksOf L W).W = W := rfl

/-- **The fast per-outcome masks are the masks of `outSig`.** -/
theorem outF_eq (d : ℕ) (B : Basis) (M : Masks) (hM : M = masksOf (surf d) (2 * d + 3)) (s : ℕ) (hs : s ≤ 7)
    (c : Pos) (lk : LocKind) (o : ℕ) :
    (outF (fi d B M) s c lk o).1 = (outSig (surf d) (2 * d + 3) B s c lk o).1 ∧
    (outF (fi d B M) s c lk o).2.1 = (outSig (surf d) (2 * d + 3) B s c lk o).2 := by
  subst hM
  have hL : (masksOf (surf d) (2 * d + 3)).layout = surf d := layout_masksOf _ _ (suppBox_surf d)
  have hsec := msec_eq d B _ rfl
  simp only [outF, outSig, sigMasks, fi, hL, masksOf_W] at hsec ⊢
  rw [hsec, brun_end _ s hs]
  exact ⟨rfl, rfl⟩

end QEC.Circ
