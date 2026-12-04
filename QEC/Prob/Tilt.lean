module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Lemma 3.5: the tilt bound

With weights `w_e = log((1 - r_e)/r_e)` and `q_e(1 - q_e) ≤ r_e ≤ q_e`, for every finite set `γ` of edges
`∑_{S ⊆ γ, w(S) ≥ w(γ)/2} ∏_{e ∈ S} q_e ≤ ∏_{e ∈ γ} 2 √(q_e/(1 - q_e))`.
-/

namespace QEC

open Finset

/-- The weight `w_e = log((1 - r_e)/r_e)`. -/
noncomputable def wt (r : ℝ) : ℝ := Real.log ((1 - r) / r)

/-- `a = 2 √(q/(1 - q))`. -/
noncomputable def aOf (q : ℝ) : ℝ := 2 * Real.sqrt (q / (1 - q))

theorem exp_half_log {t : ℝ} (ht : 0 < t) : Real.exp (Real.log t / 2) = Real.sqrt t := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
  ring_nf

/-- The factor bound in the proof of Lemma 3.5. -/
theorem factor_le {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr0 : q * (1 - q) ≤ r) (hr1 : r ≤ q) :
    q * Real.exp (wt r / 2) + Real.exp (-(wt r) / 2) ≤ aOf q := by
  have hr : 0 < r := lt_of_lt_of_le (mul_pos hq0 (by linarith)) hr0
  have hr' : r < 1 := lt_of_le_of_lt hr1 hq1
  have ht : 0 < (1 - r) / r := div_pos (by linarith) hr
  have h1 : Real.exp (wt r / 2) = Real.sqrt ((1 - r) / r) := exp_half_log ht
  have h2 : Real.exp (-(wt r) / 2) = Real.sqrt (r / (1 - r)) := by
    have : -(wt r) = Real.log (r / (1 - r)) := by
      rw [wt, ← Real.log_inv, inv_div]
    rw [this, exp_half_log (div_pos hr (by linarith))]
  rw [h1, h2, aOf, two_mul]
  have hq1' : 0 < 1 - q := by linarith
  apply add_le_add
  · -- q √((1-r)/r) ≤ √(q/(1-q))
    have hsq : q * Real.sqrt ((1 - r) / r) = Real.sqrt (q ^ 2 * ((1 - r) / r)) := by
      rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq0.le]
    rw [hsq]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc', div_le_div_iff₀ hr hq1']
    have : q * (1 - q) * (1 - r) ≤ r := by
      have := mul_le_mul_of_nonneg_left (show 1 - r ≤ 1 by linarith) (mul_pos hq0 hq1').le
      linarith
    nlinarith
  · apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by linarith) hq1']
    nlinarith

/-- **Lemma 3.5.** -/
theorem tilt {ι : Type*} [DecidableEq ι] (γ : Finset ι) (q r : ι → ℝ)
    (hq : ∀ e ∈ γ, 0 < q e ∧ q e < 1) (hr : ∀ e ∈ γ, q e * (1 - q e) ≤ r e ∧ r e ≤ q e) :
    ∑ S ∈ γ.powerset.filter (fun S => (∑ e ∈ γ, wt (r e)) / 2 ≤ ∑ e ∈ S, wt (r e)), ∏ e ∈ S, q e ≤
      ∏ e ∈ γ, aOf (q e) := by
  set f : ι → ℝ := fun e => q e * Real.exp (wt (r e) / 2)
  set g : ι → ℝ := fun e => Real.exp (-(wt (r e)) / 2)
  have hf : ∀ e ∈ γ, 0 ≤ f e := fun e he => mul_nonneg (hq e he).1.le (Real.exp_pos _).le
  have hg : ∀ e, 0 ≤ g e := fun e => (Real.exp_pos _).le
  -- each term is bounded by the tilted term
  have hterm : ∀ S ∈ γ.powerset.filter (fun S => (∑ e ∈ γ, wt (r e)) / 2 ≤ ∑ e ∈ S, wt (r e)),
      ∏ e ∈ S, q e ≤ (∏ e ∈ S, f e) * ∏ e ∈ γ \ S, g e := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hsub, hw⟩ := hS
    have hsplit : ∑ e ∈ γ, wt (r e) = ∑ e ∈ S, wt (r e) + ∑ e ∈ γ \ S, wt (r e) := by
      rw [add_comm, Finset.sum_sdiff hsub]
    have hnn : 0 ≤ (∑ e ∈ S, wt (r e) - ∑ e ∈ γ \ S, wt (r e)) / 2 := by
      rw [hsplit] at hw
      linarith
    have hexp : (∏ e ∈ S, f e) * ∏ e ∈ γ \ S, g e =
        (∏ e ∈ S, q e) * Real.exp ((∑ e ∈ S, wt (r e) - ∑ e ∈ γ \ S, wt (r e)) / 2) := by
      simp only [f, g, Finset.prod_mul_distrib]
      rw [sub_div, Real.exp_sub, Finset.sum_div, Finset.sum_div, Real.exp_sum, Real.exp_sum]
      have : ∏ x ∈ γ \ S, Real.exp (-wt (r x) / 2) = (∏ x ∈ γ \ S, Real.exp (wt (r x) / 2))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro x _
        rw [← Real.exp_neg, neg_div]
      rw [this, div_eq_mul_inv, mul_assoc]
    rw [hexp]
    have hq0 : 0 ≤ ∏ e ∈ S, q e := Finset.prod_nonneg (fun e he => (hq e (hsub he)).1.le)
    calc ∏ e ∈ S, q e = (∏ e ∈ S, q e) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp hnn) hq0
  calc _ ≤ ∑ S ∈ γ.powerset.filter (fun S => (∑ e ∈ γ, wt (r e)) / 2 ≤ ∑ e ∈ S, wt (r e)),
        (∏ e ∈ S, f e) * ∏ e ∈ γ \ S, g e := Finset.sum_le_sum hterm
    _ ≤ ∑ S ∈ γ.powerset, (∏ e ∈ S, f e) * ∏ e ∈ γ \ S, g e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S hS _
        rw [Finset.mem_powerset] at hS
        exact mul_nonneg (Finset.prod_nonneg (fun e he => hf e (hS he)))
          (Finset.prod_nonneg (fun e _ => hg e))
    _ = ∏ e ∈ γ, (f e + g e) := (Finset.prod_add f g γ).symm
    _ ≤ ∏ e ∈ γ, aOf (q e) := by
        apply Finset.prod_le_prod₀
        · intro e he
          exact add_nonneg (hf e he) (hg e)
        · intro e he
          exact factor_le (hq e he).1 (hq e he).2 (hr e he).1 (hr e he).2

end QEC
