module

public import QEC.Graph.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lemma 4.1: a local criterion for non-backtracking walks

`G` is a finite graph on `Vx V` without an edge `b1 b2`, `a_e ≥ 0`, `λ > 0`, and
`Σ(v) = ∑_{e ∋ v} a_e/(λ + a_e) ≤ 1` at every detector `v`. With `κ ≥ λ + a_e` for the edges `e` at `b2`, the
simple paths from `b1` to `b2` with `L ≥ 2` edges satisfy `∑_γ ∏_{e ∈ γ} a_e ≤ κ Σ(b1) λ^(L-1)`
(theorem `criterion_paths`).

Sums over walks are sums over arbitrary finite sets of vertex lists with the stated property, so no
enumeration of walks is needed.
-/

namespace QEC

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `NB G x0 l`: `l = [x1, …, x_{m+1}]` is a walk in `G` with `x_{m+1} = b2`, `x1, …, x_m` detectors and
`x_{i+1} ≠ x_{i-1}` for `1 ≤ i ≤ m`, where `x0` is the vertex before `x1`. -/
def NB (G : SimpleGraph (Vx V)) : Vx V → List (Vx V) → Prop
  | _, [] => False
  | _, [x] => x = .b2
  | x0, x :: y :: l => x.IsDet ∧ G.Adj x y ∧ y ≠ x0 ∧ NB G x (y :: l)

/-- The local sum `Σ(x) = ∑_{y ∼ x} a_{xy}/(λ + a_{xy})` (one term per edge at `x`). -/
noncomputable def locSum (G : SimpleGraph (Vx V)) [DecidableRel G.Adj] (a : Sym2 (Vx V) → ℝ) (lam : ℝ)
    (x : Vx V) : ℝ :=
  ∑ y ∈ univ.filter (G.Adj x), a s(x, y) / (lam + a s(x, y))

section

variable (G : SimpleGraph (Vx V)) [DecidableRel G.Adj] (a : Sym2 (Vx V) → ℝ)

/-- Inequality (4.2). -/
theorem local_ineq (ha : ∀ e, 0 ≤ a e) {lam : ℝ} (hlam : 0 < lam) {x0 x1 : Vx V} (hadj : G.Adj x0 x1)
    (hcrit : locSum G a lam x1 ≤ 1) :
    ∑ y ∈ univ.filter (fun y => G.Adj x1 y ∧ y ≠ x0), a s(x1, y) / (lam + a s(x1, y)) ≤
      lam / (lam + a s(x0, x1)) := by
  have hmem : x0 ∈ univ.filter (G.Adj x1) := by simp [hadj.symm]
  have herase : (univ.filter (G.Adj x1)).erase x0 = univ.filter (fun y => G.Adj x1 y ∧ y ≠ x0) := by
    ext y
    simp [and_comm]
  have hsplit := Finset.add_sum_erase _ (fun y => a s(x1, y) / (lam + a s(x1, y))) hmem
  rw [herase] at hsplit
  unfold locSum at hcrit
  rw [← hsplit, Sym2.eq_swap] at hcrit
  have hpos : 0 < lam + a s(x0, x1) := by linarith [ha s(x0, x1)]
  have h1 : lam / (lam + a s(x0, x1)) = 1 - a s(x0, x1) / (lam + a s(x0, x1)) := by
    field_simp
    ring
  linarith

omit [DecidableRel G.Adj] in
theorem NB_cons_cons {x0 x y : Vx V} {l : List (Vx V)} :
    NB G x0 (x :: y :: l) ↔ x.IsDet ∧ G.Adj x y ∧ y ≠ x0 ∧ NB G x (y :: l) := Iff.rfl

/-- The induction (4.1) of Lemma 4.1: walks with `m + 1` edges from the oriented edge `x0 → det v1`. -/
theorem walk_bound (ha : ∀ e, 0 ≤ a e) {lam κ : ℝ} (hlam : 0 < lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x, G.Adj x .b2 → lam + a s(x, .b2) ≤ κ) (hcrit : ∀ v : V, locSum G a lam (.det v) ≤ 1) :
    ∀ (m : ℕ) (x0 : Vx V) (v1 : V) (S : Finset (List (Vx V))), x0 ≠ .b2 → G.Adj x0 (.det v1) →
      (∀ l ∈ S, l.head? = some (.det v1) ∧ l.length = m + 2 ∧ NB G x0 l) →
      ∑ l ∈ S, lwt a l ≤ κ * lam ^ (m + 1) / (lam + a s(x0, .det v1)) := by
  intro m
  induction m with
  | zero =>
    intro x0 v1 S hx0 hadj hS
    have hpos : 0 < lam + a s(x0, .det v1) := by linarith [ha s(x0, .det v1)]
    have hloc := local_ineq G a ha hlam hadj (hcrit v1)
    -- every list in `S` is `[det v1, b2]`
    have hsub : S ⊆ {[.det v1, .b2]} := by
      intro l hl
      obtain ⟨hh, hlen, hnb⟩ := hS l hl
      match l, hh, hlen, hnb with
      | [x, y], hh, _, hnb =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨-, -, -, hy⟩ := hnb
        simp only [NB] at hy
        subst hy
        simp
    by_cases hS0 : S = ∅
    · rw [hS0, Finset.sum_empty]
      exact div_nonneg (mul_nonneg hκ0 (pow_nonneg hlam.le _)) hpos.le
    obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    have hl' := hsub hl
    rw [Finset.mem_singleton] at hl'
    obtain ⟨-, -, hnb⟩ := hS l hl
    rw [hl'] at hnb
    obtain ⟨-, hadj2, -, -⟩ := hnb
    have hb2 : (Vx.b2 : Vx V) ∈ univ.filter (fun y => G.Adj (.det v1) y ∧ y ≠ x0) := by
      simp [hadj2, hx0.symm]
    have hterm := Finset.single_le_sum
      (f := fun y => a s(.det v1, y) / (lam + a s(.det v1, y)))
      (fun y _ => div_nonneg (ha _) (by linarith [ha s(.det v1, y)])) hb2
    have hq : a s(.det v1, .b2) / (lam + a s(.det v1, .b2)) ≤ lam / (lam + a s(x0, .det v1)) :=
      le_trans hterm hloc
    have hk := hκ _ hadj2
    have hp2 : 0 < lam + a s(.det v1, .b2) := by linarith [ha s(.det v1, .b2)]
    calc ∑ l ∈ S, lwt a l ≤ ∑ l ∈ ({[.det v1, .b2]} : Finset (List (Vx V))), lwt a l :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => lwt_nonneg ha l)
      _ = (lam + a s(.det v1, .b2)) * (a s(.det v1, .b2) / (lam + a s(.det v1, .b2))) := by
          simp only [Finset.sum_singleton, lwt_cons_cons, lwt_single, mul_one]
          field_simp
      _ ≤ κ * (lam / (lam + a s(x0, .det v1))) :=
          mul_le_mul hk hq (div_nonneg (ha _) hp2.le) hκ0
      _ = κ * lam ^ (0 + 1) / (lam + a s(x0, .det v1)) := by
          rw [zero_add, pow_one, mul_div_assoc]
  | succ m ih =>
    intro x0 v1 S hx0 hadj hS
    have hpos : 0 < lam + a s(x0, .det v1) := by linarith [ha s(x0, .det v1)]
    have hloc := local_ineq G a ha hlam hadj (hcrit v1)
    set T := univ.filter (fun y => G.Adj (.det v1) y ∧ y ≠ x0) with hT
    let g : List (Vx V) → Vx V := fun l => (l.tail.head?).getD .b1
    have hmaps : ∀ l ∈ S, g l ∈ T := by
      intro l hl
      obtain ⟨hh, hlen, hnb⟩ := hS l hl
      match l, hh, hlen, hnb with
      | x :: y :: r, hh, _, hnb =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨-, hadj2, hne, -⟩ := hnb
        simp [g, T, hadj2, hne]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    -- the bound for each second vertex `y`
    have hfib : ∀ y ∈ T, ∑ l ∈ S with g l = y, lwt a l ≤
        a s(.det v1, y) * (κ * lam ^ (m + 1) / (lam + a s(.det v1, y))) := by
      intro y hy
      have hyT : G.Adj (.det v1) y ∧ y ≠ x0 := by simpa [T] using hy
      have hpy : 0 < lam + a s(.det v1, y) := by linarith [ha s(.det v1, y)]
      have hrhs : 0 ≤ a s(.det v1, y) * (κ * lam ^ (m + 1) / (lam + a s(.det v1, y))) := by
        apply mul_nonneg (ha _) (div_nonneg (mul_nonneg hκ0 (pow_nonneg hlam.le _)) hpy.le)
      -- each list in the fibre is `det v1 :: tail` with `tail` a walk from `det v1 → y`
      have hshape : ∀ l ∈ S.filter (fun l => g l = y),
          l = .det v1 :: l.tail ∧ l.tail.head? = some y ∧ l.tail.length = m + 2 ∧ NB G (.det v1) l.tail := by
        intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨hh, hlen, hnb⟩ := hS l hl.1
        match l, hh, hlen, hnb, hl with
        | x :: y' :: r, hh, hlen, hnb, hl =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          obtain ⟨-, -, -, hnb'⟩ := hnb
          have hgy : y' = y := by simpa [g] using hl.2
          subst hgy
          refine ⟨rfl, rfl, ?_, hnb'⟩
          simp only [List.tail_cons, List.length_cons] at hlen ⊢
          omega
      by_cases hdet : y.IsDet
      · obtain ⟨w, rfl⟩ : ∃ w, y = .det w := by
          cases y with
          | det w => exact ⟨w, rfl⟩
          | b1 => exact absurd hdet (by simp)
          | b2 => exact absurd hdet (by simp)
        have hinj : Set.InjOn List.tail
            ((S.filter (fun l => g l = .det w) : Finset (List (Vx V))) : Set (List (Vx V))) := by
          intro l1 h1 l2 h2 heq
          rw [(hshape l1 h1).1, (hshape l2 h2).1, heq]
        have hsum : ∑ l ∈ S with g l = .det w, lwt a l =
            a s(.det v1, .det w) * ∑ l' ∈ (S.filter (fun l => g l = .det w)).image List.tail, lwt a l' := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          obtain ⟨h1, h2, -, -⟩ := hshape l hl
          rw [h1]
          match ht : l.tail, h2 with
          | y' :: r, h2 =>
            simp only [List.head?_cons, Option.some.injEq] at h2
            subst h2
            simp
        rw [hsum]
        apply mul_le_mul_of_nonneg_left _ (ha _)
        apply ih (.det v1) w _ (by simp) hyT.1
        intro l' hl'
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
        obtain ⟨-, h2, h3, h4⟩ := hshape l hl
        exact ⟨h2, h3, h4⟩
      · have hempty : S.filter (fun l => g l = y) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro l hl
          obtain ⟨-, h2, h3, h4⟩ := hshape l hl
          match ht : l.tail, h2, h3, h4 with
          | y' :: z :: r, h2, _, h4 =>
            simp only [List.head?_cons, Option.some.injEq] at h2
            subst h2
            exact hdet h4.1
        rw [hempty, Finset.sum_empty]
        exact hrhs
    calc ∑ y ∈ T, ∑ l ∈ S with g l = y, lwt a l
        ≤ ∑ y ∈ T, a s(.det v1, y) * (κ * lam ^ (m + 1) / (lam + a s(.det v1, y))) :=
          Finset.sum_le_sum hfib
      _ = κ * lam ^ (m + 1) * ∑ y ∈ T, a s(.det v1, y) / (lam + a s(.det v1, y)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ ≤ κ * lam ^ (m + 1) * (lam / (lam + a s(x0, .det v1))) :=
          mul_le_mul_of_nonneg_left hloc (mul_nonneg hκ0 (pow_nonneg hlam.le _))
      _ = κ * lam ^ (m + 1 + 1) / (lam + a s(x0, .det v1)) := by
          rw [pow_succ]
          ring

omit [DecidableRel G.Adj] in
/-- A simple path from `b1` to `b2` gives a non-backtracking walk after its first vertex. -/
theorem NB_of_path :
    ∀ (x0 : Vx V) (l : List (Vx V)), (x0 :: l).Nodup → (x0 :: l).IsChain G.Adj →
      l.getLast? = some .b2 → .b1 ∉ l → l ≠ [] → NB G x0 l
  | _, [], _, _, _, _, h => absurd rfl h
  | x0, [x], _, _, hl, _, _ => by
    show x = .b2
    simpa using hl
  | x0, x :: y :: r, hnd, hc, hl, hb1, _ => by
    rw [List.isChain_cons_cons] at hc
    have hnd' := (List.nodup_cons.mp hnd).2
    refine ⟨?_, (List.isChain_cons_cons.mp hc.2).1, ?_, ?_⟩
    · rw [Vx.isDet_iff]
      refine ⟨fun h => hb1 (h ▸ List.mem_cons_self), fun h => ?_⟩
      have : (Vx.b2 : Vx V) ∈ y :: r := by
        have hl' : (y :: r).getLast? = some .b2 := by simpa [List.getLast?_cons_cons] using hl
        exact List.mem_of_getLast? hl'
      exact (List.nodup_cons.mp hnd').1 (h ▸ this)
    · intro h
      exact (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    · exact NB_of_path x (y :: r) hnd' hc.2 (by simpa [List.getLast?_cons_cons] using hl)
        (fun h => hb1 (List.mem_cons_of_mem _ h)) (List.cons_ne_nil _ _)

/-- **Lemma 4.1.** For `L ≥ 2`, any finite set of simple paths from `b1` to `b2` with `L` edges has
`∑_γ ∏_{e ∈ γ} a_e ≤ κ Σ(b1) λ^(L-1)`. -/
theorem criterion_paths (ha : ∀ e, 0 ≤ a e) {lam κ : ℝ} (hlam : 0 < lam) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x, G.Adj x .b2 → lam + a s(x, .b2) ≤ κ) (hcrit : ∀ v : V, locSum G a lam (.det v) ≤ 1)
    (hb12 : ¬ G.Adj .b1 .b2) (L : ℕ) (S : Finset (List (Vx V)))
    (hS : ∀ l ∈ S, IsSPath G .b1 .b2 l ∧ l.length = L + 1) :
    ∑ l ∈ S, lwt a l ≤ κ * locSum G a lam .b1 * lam ^ (L - 1) := by
  set T := univ.filter (G.Adj (.b1 : Vx V)) with hT
  let g : List (Vx V) → Vx V := fun l => (l.tail.head?).getD .b1
  -- shape of the paths
  have hshape : ∀ l ∈ S, ∃ v1 : V, l = .b1 :: l.tail ∧ l.tail.head? = some (.det v1) ∧
      G.Adj .b1 (.det v1) ∧ L = l.tail.length ∧ 2 ≤ l.tail.length ∧ NB G .b1 l.tail := by
    intro l hl
    obtain ⟨hp, hlen⟩ := hS l hl
    have hh := hp.head
    match l, hh, hp, hlen with
    | [x], hh, hp, _ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      have := hp.last
      simp only [List.getLast?_singleton, Option.some.injEq] at this
      exact absurd (hh.symm.trans this) (by simp)
    | x :: y :: r, hh, hp, hlen =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hc := hp.chain
      rw [List.isChain_cons_cons] at hc
      have hy1 : y ≠ .b1 := fun h => (List.nodup_cons.mp hp.nodup).1 (h ▸ List.mem_cons_self)
      have hy2 : y ≠ .b2 := fun h => hb12 (h ▸ hc.1)
      obtain ⟨v1, rfl⟩ : ∃ v1, y = .det v1 := by
        cases y with
        | det w => exact ⟨w, rfl⟩
        | b1 => exact absurd rfl hy1
        | b2 => exact absurd rfl hy2
      have hnb : NB G .b1 (.det v1 :: r) := by
        apply NB_of_path G .b1 (.det v1 :: r) hp.nodup hp.chain
        · simpa [List.getLast?_cons_cons] using hp.last
        · exact (List.nodup_cons.mp hp.nodup).1
        · exact List.cons_ne_nil _ _
      have hr : r ≠ [] := by
        rintro rfl
        have := hp.last
        simp at this
      refine ⟨v1, rfl, rfl, hc.1, ?_, ?_, hnb⟩
      · simp only [List.length_cons, List.tail_cons] at hlen ⊢
        omega
      · simp only [List.tail_cons, List.length_cons]
        have := List.length_pos_iff.mpr hr
        omega
  have hmaps : ∀ l ∈ S, g l ∈ T := by
    intro l hl
    obtain ⟨v1, h1, h2, h3, -⟩ := hshape l hl
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    show G.Adj .b1 ((l.tail.head?).getD .b1)
    rw [h2]
    exact h3
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ y ∈ T, ∑ l ∈ S with g l = y, lwt a l ≤
      a s(.b1, y) * (κ * lam ^ (L - 1) / (lam + a s(.b1, y))) := by
    intro y hy
    have hyT : G.Adj .b1 y := by simpa [T] using hy
    have hpy : 0 < lam + a s(.b1, y) := by linarith [ha s(.b1, y)]
    by_cases hne : (S.filter (fun l => g l = y)).Nonempty
    · obtain ⟨l0, hl0⟩ := hne
      rw [Finset.mem_filter] at hl0
      obtain ⟨w, -, h2, -, hL, hL2, -⟩ := hshape l0 hl0.1
      have hyw : y = .det w := by
        have := hl0.2
        simp only [g, h2, Option.getD_some] at this
        exact this.symm
      subst hyw
      have hinj : Set.InjOn List.tail
          ((S.filter (fun l => g l = .det w) : Finset (List (Vx V))) : Set (List (Vx V))) := by
        intro l1 h1 l2 h2' heq
        rw [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2'
        obtain ⟨_, e1, -⟩ := hshape l1 h1.1
        obtain ⟨_, e2, -⟩ := hshape l2 h2'.1
        rw [e1, e2, heq]
      have hsum : ∑ l ∈ S with g l = .det w, lwt a l =
          a s(.b1, .det w) * ∑ l' ∈ (S.filter (fun l => g l = .det w)).image List.tail, lwt a l' := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨v1, h1, h2', -⟩ := hshape l hl.1
        have hv : v1 = w := by
          have := hl.2
          simp only [g, h2', Option.getD_some, Vx.det.injEq] at this
          exact this
        subst hv
        rw [h1]
        match ht : l.tail, h2' with
        | y' :: r, h2' =>
          simp only [List.head?_cons, Option.some.injEq] at h2'
          subst h2'
          simp
      rw [hsum]
      apply mul_le_mul_of_nonneg_left _ (ha _)
      obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
      have hL1 : L - 1 = m + 1 := by omega
      rw [hL1]
      apply walk_bound G a ha hlam hκ0 hκ hcrit m .b1 w _ (by simp) hyT
      intro l' hl'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
      rw [Finset.mem_filter] at hl
      obtain ⟨v1, -, h2', -, hL', -, hnb⟩ := hshape l hl.1
      have hv : v1 = w := by
        have := hl.2
        simp only [g, h2', Option.getD_some, Vx.det.injEq] at this
        exact this
      subst hv
      exact ⟨h2', by omega, hnb⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      apply mul_nonneg (ha _) (div_nonneg (mul_nonneg hκ0 (pow_nonneg hlam.le _)) hpy.le)
  calc ∑ y ∈ T, ∑ l ∈ S with g l = y, lwt a l
      ≤ ∑ y ∈ T, a s(.b1, y) * (κ * lam ^ (L - 1) / (lam + a s(.b1, y))) := Finset.sum_le_sum hfib
    _ = κ * locSum G a lam .b1 * lam ^ (L - 1) := by
        unfold locSum
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring

end

end QEC
