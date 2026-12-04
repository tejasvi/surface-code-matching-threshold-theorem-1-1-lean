module

public import QEC.Circuit.Fast

@[expose] public section

/-!
# The literal masks are the masks of `surf d`
-/

namespace QEC.Circ

theorem suppBox_surf (d : ℕ) : SuppBox (surf d) (2 * d + 3) := by
  intro p hp
  unfold inner at hp
  unfold surf
  have h1 : ¬ IsData d p := by
    unfold IsData
    push_cast at hp ⊢
    omega
  have h2 : ¬ IsMeas d p := by
    unfold IsMeas
    push_cast at hp ⊢
    omega
  simp [h1, h2]

/-- The layout read from the masks of a layout supported in the inner box is the layout. -/
theorem layout_masksOf (L : Layout) (W : ℕ) (hL : SuppBox L W) : (masksOf L W).layout = L := by
  funext p
  unfold Masks.layout masksOf
  by_cases hb : inBox W p
  · simp only [hb, if_true, testBit_kmask L W _ p hb]
    cases h : L p <;> simp
  · have : ¬ inner W p := fun h => hb (inner_inBox h)
    simp [hb, hL p this]

end QEC.Circ
