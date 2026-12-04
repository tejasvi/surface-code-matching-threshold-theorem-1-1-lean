module

public import QEC.Circuit.CheckCorrect

@[expose] public section

/-!
# Representatives

`repD d` is `d` for `d ≤ 9` and `13` otherwise; `repP d p` maps a point of the layout of distance `d` to a point of
the layout of distance `repD d` with the same window of radius 9 (`winRep_rep`): coordinates near a side keep their
distance to that side, far coordinates go to `[11, 14]` with the same residue mod 4.
-/

namespace QEC.Circ

/-- The representative distance. -/
def repD (d : ℕ) : ℕ := if d ≤ 9 then d else 13

/-- The representative of one coordinate. -/
def repC (d : ℕ) (x : ℤ) : ℤ :=
  if d ≤ 9 then x
  else if x ≤ 10 then x
  else if 2 * (d : ℤ) - x ≤ 10 then x + 26 - 2 * d
  else 11 + (x - 11) % 4

/-- The representative of a point. -/
def repP (d : ℕ) (p : Pos) : Pos := (repC d p.1, repC d p.2)

theorem repC_props (d : ℕ) (hd : d % 2 = 1) (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x ≤ 2 * d) :
    (repC d x - x) % 4 = 0 ∧ SideMatch 9 x (repC d x) ∧ SideMatch 9 (2 * d - x) (2 * (repD d) - repC d x) := by
  unfold repC repD SideMatch
  split_ifs with h1 h2 h3 <;> push_cast <;> omega

theorem winRep_rep (d : ℕ) (hd : d % 2 = 1) (p : Pos) (h0 : 0 ≤ p.1 ∧ p.1 ≤ 2 * d ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * d) :
    WinRep 9 d (repD d) p (repP d p) := by
  obtain ⟨a1, a2, a3⟩ := repC_props d hd p.1 h0.1 h0.2.1
  obtain ⟨b1, b2, b3⟩ := repC_props d hd p.2 h0.2.2.1 h0.2.2.2
  exact ⟨a1, b1, a2, a3, b2, b3⟩

theorem repD_ge (d : ℕ) (hd : 1 ≤ d) : 1 ≤ repD d := by unfold repD; split_ifs <;> omega

theorem repD_mem (d : ℕ) (hd3 : 3 ≤ d) (hd : d % 2 = 1) : repD d ∈ [3, 5, 7, 9, 13] := by
  unfold repD
  split_ifs with h
  · have : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · simp

/-- The window agreement from a representative. -/
theorem agree_of_winRep {R : ℤ} {d d' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') {p p' : Pos} (h : WinRep R d d' p p') :
    AgreeOn (surf d) ((surf d').shift (p' - p)) p R := by
  intro q hq
  have := surf_window hd hd' h (q - p) (by unfold near at *; simp only [Prod.fst_sub, Prod.snd_sub] at *; omega)
  rw [add_sub_cancel] at this
  rw [this, shift_apply]
  congr 1
  abel

theorem logRow_of_winRep {d d' : ℕ} {p p' : Pos} (h : WinRep 9 d d' p p') (B : Basis) (o : Pos)
    (ho : -8 ≤ o.1 ∧ o.1 ≤ 8 ∧ -8 ≤ o.2 ∧ o.2 ≤ 8) : logRow B (p + o) ↔ logRow B (p' + o) := by
  obtain ⟨-, -, hl, -, hb, -⟩ := h
  unfold SideMatch at hl hb
  cases B <;> simp only [logRow, Prod.fst_add, Prod.snd_add] <;> omega

theorem row2_of_winRep {d d' : ℕ} {p p' : Pos} (h : WinRep 9 d d' p p') (B : Basis) (o : Pos)
    (ho : -8 ≤ o.1 ∧ o.1 ≤ 8 ∧ -8 ≤ o.2 ∧ o.2 ≤ 8) : rowOf B (p + o) = 2 ↔ rowOf B (p' + o) = 2 := by
  obtain ⟨-, -, hl, -, hb, -⟩ := h
  unfold SideMatch at hl hb
  cases B <;> simp only [rowOf, Prod.fst_add, Prod.snd_add] <;> omega

theorem rowT_of_winRep {d d' : ℕ} {p p' : Pos} (h : WinRep 9 d d' p p') (B : Basis) (o : Pos)
    (ho : -8 ≤ o.1 ∧ o.1 ≤ 8 ∧ -8 ≤ o.2 ∧ o.2 ≤ 8) :
    2 * (d : ℤ) - rowOf B (p + o) = 2 ↔ 2 * (d' : ℤ) - rowOf B (p' + o) = 2 := by
  obtain ⟨-, -, -, hr, -, ht⟩ := h
  unfold SideMatch at hr ht
  cases B <;> simp only [rowOf, Prod.fst_add, Prod.snd_add] <;> omega

/-- **Fault representative**: window and round data. -/
theorem faultMatch_rep {d T : ℕ} (B : Basis) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T) {c : Pos}
    (hc : 0 ≤ c.1 ∧ c.1 ≤ 2 * d ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 * d) {ρ : ℕ} (hρ : ρ < T) :
    FaultMatch d (repD d) T 2 B c (repP d c) ρ (min ρ 1) := by
  have hw := winRep_rep d hd c hc
  refine ⟨(agree_of_winRep (by omega) (repD_ge d (by omega)) hw).mono (by norm_num), ?_, ?_, ?_, ?_, hρ,
    by omega, hT, by norm_num⟩
  · intro δ hδ; exact logRow_of_winRep hw B δ (by omega)
  · intro δ hδ; exact row2_of_winRep hw B δ (by omega)
  · intro δ hδ; exact rowT_of_winRep hw B δ (by omega)
  · omega

/-- The representative layer data: `(T', r')`. -/
def repLay (T r : ℕ) : ℕ × ℕ :=
  if r = 0 then (1, 0) else if r = 1 then (if r < T then (2, 1) else (1, 1)) else (if r < T then (3, 2) else (2, 2))

/-- **Detector representative**. -/
theorem detMatch_rep {d T : ℕ} (B : Basis) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T) {m : Pos}
    (hm : surf d m = B.sec) {r : ℕ} (hr : r ≤ T) :
    DetMatch d (repD d) T (repLay T r).1 B m (repP d m) r (repLay T r).2 := by
  have hb := surf_box (by rw [hm]; cases B <;> decide)
  have hw := winRep_rep d hd m hb
  have hag := agree_of_winRep (by omega) (repD_ge d (by omega)) hw
  refine ⟨hag, ?_, ?_, ?_, ?_, hr, ?_, hT, ?_, hm⟩
  · intro p hp
    have := logRow_of_winRep hw B (p - m) (by unfold near at hp; simp only [Prod.fst_sub, Prod.snd_sub]; omega)
    rw [add_sub_cancel] at this
    rw [this, show repP d m + (p - m) = p + (repP d m - m) by abel]
  all_goals (unfold repLay; split_ifs <;> simp_all <;> omega)

end QEC.Circ
