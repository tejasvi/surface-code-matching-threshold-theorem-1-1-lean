module

public import QEC.Circuit.Thm11Circ

@[expose] public section

/-!
# The memory experiment with many faults

`runInj L inj g` runs the circuit over the global steps `0, …, g` (step `g = 8ρ + s` is step `s` of round `ρ`,
with the data preparation in round 0), adding the frame `inj g` after step `g`. All steps are linear, so the run is
linear in the injected frames (`runInj_xorL`), and a single injected frame gives the single-fault propagation
(`runInj_single`). This identifies the detector values and the logical flip of the experiment with any set of
faults with the XOR of the single-fault values (`physDet_eq`, `physLog_eq`), i.e. with `Model.syn` and `Model.flip`.
-/

namespace QEC.Circ

open Finset

/-! ## XOR of frames -/

theorem Frame.add_comm (F G : Frame) : Frame.add F G = Frame.add G F := by
  ext p <;> simp [Frame.add, Bool.xor_comm]

theorem Frame.add_assoc (F G H : Frame) : Frame.add (Frame.add F G) H = Frame.add F (Frame.add G H) := by
  ext p <;> simp [Frame.add, Bool.xor_assoc]

theorem Frame.add_zero (F : Frame) : Frame.add F Frame.zero = F := by
  ext p <;> simp [Frame.add, Frame.zero]

theorem Frame.zero_add (F : Frame) : Frame.add Frame.zero F = F := by
  ext p <;> simp [Frame.add, Frame.zero]

/-- XOR of a list of frames. -/
def xorL (l : List Frame) : Frame := l.foldr Frame.add Frame.zero

theorem xorL_nil : xorL [] = Frame.zero := rfl

theorem xorL_cons (F : Frame) (l : List Frame) : xorL (F :: l) = Frame.add F (xorL l) := rfl

theorem xorL_map_add {α : Type*} (l : List α) (a b : α → Frame) :
    xorL (l.map (fun i => Frame.add (a i) (b i))) = Frame.add (xorL (l.map a)) (xorL (l.map b)) := by
  induction l with
  | nil => simp [xorL_nil, Frame.add_zero]
  | cons i l ih =>
    simp only [List.map_cons, xorL_cons, ih]
    ext p <;> simp only [Frame.add] <;> cases a i |>.x p <;> cases b i |>.x p <;>
      cases (xorL (l.map a)).x p <;> cases (xorL (l.map b)).x p <;> cases a i |>.z p <;> cases b i |>.z p <;>
      cases (xorL (l.map a)).z p <;> cases (xorL (l.map b)).z p <;> rfl

/-! ## Linearity of the steps -/

theorem cxLayer_add (L : Layout) (k : ℕ) (F G : Frame) :
    cxLayer L k (Frame.add F G) = Frame.add (cxLayer L k F) (cxLayer L k G) := by
  ext p
  · simp only [cxLayer, Frame.add]
    generalize F.x p = a1; generalize G.x p = a2
    generalize F.x (p - dX k) = b1; generalize G.x (p - dX k) = b2
    generalize F.x (p + dZ k) = c1; generalize G.x (p + dZ k) = c2
    generalize decide (L p = .data ∧ L (p - dX k) = .mx) = g1
    generalize decide (L p = .mz ∧ L (p + dZ k) = .data) = g2
    revert a1 a2 b1 b2 c1 c2 g1 g2; decide
  · simp only [cxLayer, Frame.add]
    generalize F.z p = a1; generalize G.z p = a2
    generalize F.z (p + dX k) = b1; generalize G.z (p + dX k) = b2
    generalize F.z (p - dZ k) = c1; generalize G.z (p - dZ k) = c2
    generalize decide (L p = .mx ∧ L (p + dX k) = .data) = g1
    generalize decide (L p = .data ∧ L (p - dZ k) = .mz) = g2
    revert a1 a2 b1 b2 c1 c2 g1 g2; decide

theorem step_add (L : Layout) (prep : Bool) (i : ℕ) (F G : Frame) :
    step L prep i (Frame.add F G) = Frame.add (step L prep i F) (step L prep i G) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · ext p <;> simp only [step, resetLayer, Frame.add] <;> split_ifs <;> rfl
  · ext p <;> simp only [step, hLayer_x, hLayer_z, Frame.add] <;> split_ifs <;> rfl
  · exact cxLayer_add L 0 F G
  · exact cxLayer_add L 1 F G
  · exact cxLayer_add L 2 F G
  · exact cxLayer_add L 3 F G
  · ext p <;> simp only [step, hLayer_x, hLayer_z, Frame.add] <;> split_ifs <;> rfl
  · rfl

theorem step_zero (L : Layout) (prep : Bool) (i : ℕ) : step L prep i Frame.zero = Frame.zero := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · ext p <;> simp [step, resetLayer, Frame.zero]
  · ext p <;> simp [step, hLayer_x, hLayer_z, Frame.zero]
  all_goals first | rfl | (ext p <;> simp [step, cxLayer, Frame.zero])
  all_goals (ext p <;> simp [step, hLayer_x, hLayer_z, Frame.zero])

theorem step_xorL {α : Type*} (L : Layout) (prep : Bool) (i : ℕ) (l : List α) (f : α → Frame) :
    step L prep i (xorL (l.map f)) = xorL (l.map (fun a => step L prep i (f a))) := by
  induction l with
  | nil => exact step_zero L prep i
  | cons a l ih => simp only [List.map_cons, xorL_cons, step_add, ih]

/-! ## The global timeline -/

/-- Global step `g = 8ρ + s`: step `s` of round `ρ` (round 0 prepares the data qubits in step (S1)). -/
def stepG (L : Layout) (g : ℕ) : Frame → Frame := step L (decide (g < 8)) (g % 8)

/-- Propagation through the global steps `g'+1, …, g'+n`. -/
def propG (L : Layout) (g' : ℕ) : ℕ → Frame → Frame
  | 0, F => F
  | n + 1, F => stepG L (g' + n + 1) (propG L g' n F)

/-- The run that adds the frame `inj g` after the global step `g`, starting from the empty frame. -/
def runInj (L : Layout) (inj : ℕ → Frame) : ℕ → Frame
  | g + 1 => Frame.add (stepG L (g + 1) (runInj L inj g)) (inj (g + 1))
  | 0 => Frame.add (stepG L 0 Frame.zero) (inj 0)

/-- **Linearity of the run** in the injected frames. -/
theorem runInj_xorL {α : Type*} (L : Layout) (l : List α) (f : α → ℕ → Frame) :
    ∀ g, runInj L (fun g => xorL (l.map (fun a => f a g))) g = xorL (l.map (fun a => runInj L (f a) g)) := by
  intro g
  induction g with
  | zero =>
    simp only [runInj, stepG, step_zero, Frame.zero_add]
  | succ g ih =>
    simp only [runInj]
    rw [ih, stepG, step_xorL, ← xorL_map_add]

/-- The single injection of `F0` after the global step `g₀`. -/
def single (g₀ : ℕ) (F0 : Frame) : ℕ → Frame := fun g => if g = g₀ then F0 else Frame.zero

theorem runInj_single_lt (L : Layout) (g₀ : ℕ) (F0 : Frame) : ∀ g, g < g₀ → runInj L (single g₀ F0) g = Frame.zero
  | 0, h => by simp [runInj, single, stepG, step_zero, Frame.add_zero, show (0 : ℕ) ≠ g₀ by omega]
  | g + 1, h => by
    simp only [runInj, single, show g + 1 ≠ g₀ by omega, if_false]
    rw [runInj_single_lt L g₀ F0 g (by omega), stepG, step_zero, Frame.add_zero]

/-- **A single injected frame** propagates by the steps after its injection. -/
theorem runInj_single (L : Layout) (g₀ : ℕ) (F0 : Frame) :
    ∀ n, runInj L (single g₀ F0) (g₀ + n) = propG L g₀ n F0
  | 0 => by
    rcases g₀ with _ | g₀
    · simp [runInj, single, stepG, step_zero, Frame.zero_add, propG]
    · simp only [Nat.add_zero, runInj, single, if_true]
      rw [runInj_single_lt L _ F0 g₀ (by omega), stepG, step_zero, Frame.zero_add]
      rfl
  | n + 1 => by
    rw [show g₀ + (n + 1) = (g₀ + n) + 1 by omega]
    simp only [runInj, single, show g₀ + n + 1 ≠ g₀ by omega, if_false, Frame.add_zero]
    rw [runInj_single L g₀ F0 n]
    rfl

theorem propG_add (L : Layout) (g' : ℕ) (F : Frame) : ∀ a b, propG L g' (a + b) F = propG L (g' + a) b (propG L g' a F)
  | a, 0 => rfl
  | a, b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [propG]
    rw [propG_add L g' F a b, show g' + (a + b) + 1 = g' + a + b + 1 by omega]

theorem runSteps_last (L : Layout) (prep : Bool) : ∀ (m i : ℕ) (G : Frame),
    runSteps L prep i (m + 1) G = step L prep (i + m) (runSteps L prep i m G) := by
  intro m
  induction m with
  | zero => intro i G; rfl
  | succ m ihm =>
    intro i G
    rw [runSteps_succ, ihm (i + 1), runSteps_succ]
    congr 1
    omega

theorem step_prep (L : Layout) (b : Bool) (j : ℕ) (G : Frame) (hj : 1 ≤ j) : step L b j G = step L false j G := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  · omega
  all_goals rfl

/-- Within a round, the propagation is `runSteps` (the preparation in (S1) is never re-applied). -/
theorem propG_inRound (L : Layout) (ρ s : ℕ) (F : Frame) :
    ∀ n, s + n ≤ 7 → propG L (8 * ρ + s) n F = runSteps L false (s + 1) n F := by
  intro n
  induction n generalizing F with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have e1 : propG L (8 * ρ + s) (n + 1) F = stepG L (8 * ρ + s + n + 1) (propG L (8 * ρ + s) n F) := rfl
    rw [e1, ih F (by omega), runSteps_last L false n (s + 1) F, stepG]
    rw [show (8 * ρ + s + n + 1) % 8 = s + 1 + n by omega]
    exact step_prep _ _ _ _ (by omega)

/-- A full round from the end of a round. -/
theorem propG_round (L : Layout) (ρ : ℕ) (F : Frame) : propG L (8 * ρ + 7) 8 F = measFrame L F := by
  rw [propG_add L _ F 1 7]
  have e2 : propG L (8 * ρ + 7) 1 F = step L false 0 F := by
    show stepG L (8 * ρ + 7 + 0 + 1) F = _
    simp only [stepG]
    rw [show (8 * ρ + 7 + 0 + 1) % 8 = 0 by omega, show decide (8 * ρ + 7 + 0 + 1 < 8) = false by simp]
  rw [e2, show 8 * ρ + 7 + 1 = 8 * (ρ + 1) + 0 by ring, propG_inRound L (ρ + 1) 0 _ 7 (by omega)]
  have : runSteps L false 0 8 F = runSteps L false (0 + 1) 7 (step L false 0 F) := rfl
  rw [← this, runSteps_last L false 7 0 F]
  rfl

end QEC.Circ
