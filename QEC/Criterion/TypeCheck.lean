module

public import QEC.Data.Types
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The criterion (5.1) of Theorem 1.1 for the node types

For every node type `t` (a list of edges, each given by its numerator `n = 15 c_e` and an untrusted bound `u`),
we check in `Nat` arithmetic that
* `u / D ≥ √(q/(1-q))` with `q = n p / 15`, and `q < 1/2`;
* `∑_e A_e / (λ + A_e) ≤ 1` with `A_e = 2 u_e / D`.
Then `∑_e a_e / (λ + a_e) ≤ 1` for the real weights `a_e = 2 √(q_e/(1-q_e))` (theorem `criterion_of_check`).

`checkAll_kernel` uses `decide +kernel` (version 3); `checkAll_native`, which the supplement proves by `native_decide`
(version 2), is proved here by `checkAll_kernel`.
-/

namespace QEC

/-- Rational parameters of a criterion check: `p = pn/pd`, `λ = ln/ld`, square-root bounds over `D`. -/
structure CheckParams where
  pn : ℕ
  pd : ℕ
  ln : ℕ
  ld : ℕ
  D : ℕ

/-- Theorem 1.1: `p* = 13/12500`, `λ = 9997/10000`, `D = 10^12`. -/
def thm11Params : CheckParams := ⟨13, 12500, 9997, 10000, 10 ^ 12⟩

/-- `u / D ≥ √(q/(1-q))` and `q < 1/2`, where `q = n pn / (15 pd)`; in `Nat` arithmetic. -/
def sqrtOK (P : CheckParams) (e : ℕ × ℕ) : Bool :=
  Nat.ble (2 * e.1 * P.pn + 1) (15 * P.pd) &&
    Nat.ble (e.1 * P.pn * P.D ^ 2) (e.2 ^ 2 * (15 * P.pd - e.1 * P.pn))

/-- The fraction `A/(λ+A)` for `A = 2u/D`, as a numerator-denominator pair. -/
def termAB (P : CheckParams) (e : ℕ × ℕ) : ℕ × ℕ :=
  (2 * e.2 * P.ld, P.ln * P.D + 2 * e.2 * P.ld)

/-- `∑ a_i / b_i` as one fraction `N / M`. -/
def foldSum : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | ab :: r => ((foldSum r).1 * ab.2 + ab.1 * (foldSum r).2, (foldSum r).2 * ab.2)

/-- The check for one node type. -/
def checkType (P : CheckParams) (t : List (ℕ × ℕ)) : Bool :=
  t.all (sqrtOK P) && Nat.ble (foldSum (t.map (termAB P))).1 (foldSum (t.map (termAB P))).2

/-- The check for all 29 + 29 node types of Theorem 1.1. -/
def checkAll : Bool :=
  Data.typesZ.all (checkType thm11Params) && Data.typesX.all (checkType thm11Params)

theorem checkAll_kernel : checkAll = true := by decide +kernel

theorem checkAll_native : checkAll = true := checkAll_kernel


/-! ## From the `Nat` check to real numbers -/

/-- The weight `a_e = 2 √(q_e / (1 - q_e))` with `q_e = c p`. -/
noncomputable def aE (p c : ℝ) : ℝ := 2 * Real.sqrt (c * p / (1 - c * p))

theorem foldSum_spec (l : List (ℕ × ℕ)) (hl : ∀ ab ∈ l, 0 < ab.2) :
    0 < (foldSum l).2 ∧
      ((foldSum l).1 : ℝ) / (foldSum l).2 = (l.map (fun ab => (ab.1 : ℝ) / ab.2)).sum := by
  induction l with
  | nil => simp [foldSum]
  | cons ab r ih =>
    obtain ⟨hpos, heq⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hb : 0 < ab.2 := hl ab (List.mem_cons_self)
    refine ⟨by simp only [foldSum]; positivity, ?_⟩
    simp only [foldSum, List.map_cons, List.sum_cons]
    rw [← heq]
    have h1 : (0 : ℝ) < (foldSum r).2 := by exact_mod_cast hpos
    have h2 : (0 : ℝ) < ab.2 := by exact_mod_cast hb
    push_cast
    field_simp
    ring

/-- `x / (λ + x)` is monotone on `x ≥ 0` for `λ > 0`. -/
theorem div_add_mono {lam x y : ℝ} (hl : 0 < lam) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (lam + x) ≤ y / (lam + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- One edge: the real term is at most the rational term. -/
theorem term_le (P : CheckParams) (e : ℕ × ℕ) (hD : 0 < P.D) (hln : 0 < P.ln) (hld : 0 < P.ld)
    (hpd : 0 < P.pd) (h : sqrtOK P e = true) :
    aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15) / ((P.ln : ℝ) / P.ld + aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15)) ≤
      ((termAB P e).1 : ℝ) / (termAB P e).2 := by
  simp only [sqrtOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hhalf, hsq⟩ := h
  have hDr : (0 : ℝ) < P.D := by exact_mod_cast hD
  have hpdr : (0 : ℝ) < P.pd := by exact_mod_cast hpd
  have hden : e.1 * P.pn < 15 * P.pd := by
    have : 2 * e.1 * P.pn = 2 * (e.1 * P.pn) := by ring
    omega
  have hdenr : (e.1 : ℝ) * P.pn < 15 * P.pd := by exact_mod_cast hden
  -- q / (1 - q) = n pn / (15 pd - n pn)
  have hx : (e.1 : ℝ) / 15 * (P.pn / P.pd) / (1 - (e.1 : ℝ) / 15 * (P.pn / P.pd)) =
      (e.1 * P.pn : ℝ) / (15 * P.pd - e.1 * P.pn) := by
    have : (15 : ℝ) * P.pd - e.1 * P.pn ≠ 0 := by linarith
    field_simp
  -- √x ≤ u / D
  have hsqr : Real.sqrt ((e.1 : ℝ) / 15 * (P.pn / P.pd) / (1 - (e.1 : ℝ) / 15 * (P.pn / P.pd))) ≤
      (e.2 : ℝ) / P.D := by
    rw [hx]
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_le_iff₀ (by linarith), div_pow, ← mul_div_right_comm, le_div_iff₀ (by positivity)]
    have hsq' : ((e.1 * P.pn * P.D ^ 2 : ℕ) : ℝ) ≤ ((e.2 ^ 2 * (15 * P.pd - e.1 * P.pn) : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast [Nat.cast_sub hden.le] at hsq'
    linarith
  have hA : aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15) ≤ 2 * ((e.2 : ℝ) / P.D) := by
    unfold aE
    linarith
  have hlam : (0 : ℝ) < (P.ln : ℝ) / P.ld := by positivity
  have h0 : 0 ≤ aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15) := by unfold aE; positivity
  calc _ ≤ 2 * ((e.2 : ℝ) / P.D) / ((P.ln : ℝ) / P.ld + 2 * ((e.2 : ℝ) / P.D)) :=
        div_add_mono hlam h0 hA
    _ = ((termAB P e).1 : ℝ) / (termAB P e).2 := by
        simp only [termAB]
        push_cast
        have hldr : (0 : ℝ) < P.ld := by exact_mod_cast hld
        field_simp

/-- **The criterion (5.1)** for one node type from its `Nat` check. -/
theorem criterion_of_check (P : CheckParams) (t : List (ℕ × ℕ)) (hD : 0 < P.D) (hln : 0 < P.ln)
    (hld : 0 < P.ld) (hpd : 0 < P.pd) (h : checkType P t = true) :
    (t.map (fun e => aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15) /
      ((P.ln : ℝ) / P.ld + aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15)))).sum ≤ 1 := by
  simp only [checkType, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨hall, hNM⟩ := h
  have hb : ∀ ab ∈ t.map (termAB P), 0 < ab.2 := by
    intro ab hab
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hab
    simp only [termAB]
    have : 0 < P.ln * P.D := Nat.mul_pos hln hD
    omega
  obtain ⟨hMpos, hsum⟩ := foldSum_spec _ hb
  have hle : (t.map (fun e => aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15) /
      ((P.ln : ℝ) / P.ld + aE ((P.pn : ℝ) / P.pd) ((e.1 : ℝ) / 15)))).sum ≤
      ((t.map (termAB P)).map (fun ab => (ab.1 : ℝ) / ab.2)).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro e he
    exact term_le P e hD hln hld hpd (hall e he)
  have hfin : ((foldSum (t.map (termAB P))).1 : ℝ) / (foldSum (t.map (termAB P))).2 ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hMpos)]
    exact_mod_cast hNM
  linarith [hsum ▸ hfin]

/-- **Theorem 1.1, criterion (5.1)**: for every node type `t` of either basis,
`∑_{e ∈ t} a_e/(0.9997 + a_e) ≤ 1` at `p* = 13/12500`, with `a_e = 2√(q_e/(1-q_e))`, `q_e = c_e p*`. -/
theorem criterion_types_native :
    ∀ t ∈ Data.typesZ ++ Data.typesX,
      (t.map (fun e => aE ((13 : ℝ) / 12500) ((e.1 : ℝ) / 15) /
        ((9997 : ℝ) / 10000 + aE ((13 : ℝ) / 12500) ((e.1 : ℝ) / 15)))).sum ≤ 1 := by
  intro t ht
  have h := checkAll_native
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  have hc : checkType thm11Params t = true := by
    rcases List.mem_append.mp ht with ht | ht
    · exact h.1 t ht
    · exact h.2 t ht
  have := criterion_of_check thm11Params t (by decide) (by decide) (by decide) (by decide) hc
  simpa [thm11Params] using this

/-- The same statement from the kernel-checked `checkAll_kernel` (standard axioms only). -/
theorem criterion_types_kernel :
    ∀ t ∈ Data.typesZ ++ Data.typesX,
      (t.map (fun e => aE ((13 : ℝ) / 12500) ((e.1 : ℝ) / 15) /
        ((9997 : ℝ) / 10000 + aE ((13 : ℝ) / 12500) ((e.1 : ℝ) / 15)))).sum ≤ 1 := by
  intro t ht
  have h := checkAll_kernel
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  have hc : checkType thm11Params t = true := by
    rcases List.mem_append.mp ht with ht | ht
    · exact h.1 t ht
    · exact h.2 t ht
  have := criterion_of_check thm11Params t (by decide) (by decide) (by decide) (by decide) hc
  simpa [thm11Params] using this

end QEC
