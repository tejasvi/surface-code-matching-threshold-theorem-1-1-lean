module

public import QEC.Circuit.MaskFacts

@[expose] public section

/-! The literal masks equal `masksOf (surf d) (2d+3)` (kernel evaluation). -/

namespace QEC.Circ

set_option maxRecDepth 100000

theorem lit3_eq : lit3 = masksOf (surf 3) 9 := by
  have h1 : lit3.md = kmask (surf 3) 9 .data := by decide +kernel
  have h2 : lit3.mx = kmask (surf 3) 9 .mx := by decide +kernel
  have h3 : lit3.mz = kmask (surf 3) 9 .mz := by decide +kernel
  unfold masksOf
  rw [← h1, ← h2, ← h3]
  rfl

theorem lit3_layout : (lit3).layout = surf 3 := by
  rw [lit3_eq]; exact layout_masksOf _ _ (suppBox_surf 3)

theorem lit5_eq : lit5 = masksOf (surf 5) 13 := by
  have h1 : lit5.md = kmask (surf 5) 13 .data := by decide +kernel
  have h2 : lit5.mx = kmask (surf 5) 13 .mx := by decide +kernel
  have h3 : lit5.mz = kmask (surf 5) 13 .mz := by decide +kernel
  unfold masksOf
  rw [← h1, ← h2, ← h3]
  rfl

theorem lit5_layout : (lit5).layout = surf 5 := by
  rw [lit5_eq]; exact layout_masksOf _ _ (suppBox_surf 5)

theorem lit7_eq : lit7 = masksOf (surf 7) 17 := by
  have h1 : lit7.md = kmask (surf 7) 17 .data := by decide +kernel
  have h2 : lit7.mx = kmask (surf 7) 17 .mx := by decide +kernel
  have h3 : lit7.mz = kmask (surf 7) 17 .mz := by decide +kernel
  unfold masksOf
  rw [← h1, ← h2, ← h3]
  rfl

theorem lit7_layout : (lit7).layout = surf 7 := by
  rw [lit7_eq]; exact layout_masksOf _ _ (suppBox_surf 7)

theorem lit9_eq : lit9 = masksOf (surf 9) 21 := by
  have h1 : lit9.md = kmask (surf 9) 21 .data := by decide +kernel
  have h2 : lit9.mx = kmask (surf 9) 21 .mx := by decide +kernel
  have h3 : lit9.mz = kmask (surf 9) 21 .mz := by decide +kernel
  unfold masksOf
  rw [← h1, ← h2, ← h3]
  rfl

theorem lit9_layout : (lit9).layout = surf 9 := by
  rw [lit9_eq]; exact layout_masksOf _ _ (suppBox_surf 9)

theorem lit13_eq : lit13 = masksOf (surf 13) 29 := by
  have h1 : lit13.md = kmask (surf 13) 29 .data := by decide +kernel
  have h2 : lit13.mx = kmask (surf 13) 29 .mx := by decide +kernel
  have h3 : lit13.mz = kmask (surf 13) 29 .mz := by decide +kernel
  unfold masksOf
  rw [← h1, ← h2, ← h3]
  rfl

theorem lit13_layout : (lit13).layout = surf 13 := by
  rw [lit13_eq]; exact layout_masksOf _ _ (suppBox_surf 13)

end QEC.Circ
