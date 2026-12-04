module

public import QEC.Graph.Criterion
public import QEC.Graph.PathExists
public import QEC.Prob.FaultModel
public import QEC.Prob.Tilt

@[expose] public section

/-!
# From matching failure to weighted paths (§3) and the geometric bound

* `Model.Pfail`: the probability that some minimum-weight correction for the observed syndrome makes the
  decoder fail (§1.3: the results hold for every minimizer).
* Lemma 3.3 (`half_weight`), Proposition 3.6 (`pfail_le_paths`), Lemma 3.2 (`length_ge_of_rows`).
* `pfail_le_geom`: Proposition 3.6 + Lemma 4.1 summed over path lengths `L ≥ d`.
-/

namespace QEC

open Finset
open scoped symmDiff

variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of a set of edges, `w(C) = ∑_{e ∈ C} log((1 - r_e)/r_e)`. -/
noncomputable def wsum {X : Type*} (r : X → ℝ) (C : Finset X) : ℝ := ∑ e ∈ C, wt (r e)

namespace Model

variable (M : Model V O)

/-- `C` is a set of edges of the decoding graph with `∂C = A` and minimum weight among those. -/
def IsMinimizer (r : Sym2 (Vx V) → ℝ) (A : Finset V) (C : Finset (Sym2 (Vx V))) : Prop :=
  C ⊆ M.Eg ∧ bd C = A ∧ ∀ C' ⊆ M.Eg, bd C' = A → wsum r C ≤ wsum r C'

/-- The decoder with output `C` fails: its prediction, the parity of `|C ∩ δ(b1)|`, differs from the
actual flip of the logical outcome. -/
def Fails (ω : Config O) (C : Finset (Sym2 (Vx V))) : Prop := ¬ (Odd (vdeg C .b1) ↔ M.flip ω)

/-- The failure probability: the probability that some minimizer for the observed syndrome fails. -/
noncomputable def Pfail (r : Sym2 (Vx V) → ℝ) : ℝ :=
  Pr M.μ (fun ω => ∃ C, M.IsMinimizer r (M.syn ω) C ∧ M.Fails ω C)

/-- Admissible weights: `q_e (1 - q_e) ≤ r_e ≤ q_e` on every edge. -/
def Admissible (r : Sym2 (Vx V) → ℝ) : Prop := ∀ e ∈ M.Eg, M.q e * (1 - M.q e) ≤ r e ∧ r e ≤ M.q e

open scoped Classical in
/-- The simple paths from `b1` to `b2` in the decoding graph. -/
noncomputable def paths : Finset (List (Vx V)) :=
  ((univ : Finset {l : List (Vx V) // l.Nodup}).map (Function.Embedding.subtype _)).filter
    (IsSPath M.G .b1 .b2)

theorem mem_paths {l : List (Vx V)} : l ∈ M.paths ↔ IsSPath M.G .b1 .b2 l := by
  classical
  simp only [paths, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨⟨l, h.nodup⟩, rfl⟩, h⟩

theorem pedges_subset_Eg {l : List (Vx V)} (hl : IsSPath M.G .b1 .b2 l) : pedges l ⊆ M.Eg := by
  intro e he
  exact ledges_subset_of_chain hl.chain e (List.mem_toFinset.mp he)

/-- **Lemma 3.3.** For a simple path `γ ⊆ E △ C` from `b1` to `b2`, `w(γ ∩ E) ≥ w(γ)/2`. -/
theorem half_weight {r : Sym2 (Vx V) → ℝ} {A : Finset V} {E C : Finset (Sym2 (Vx V))}
    (hC : M.IsMinimizer r A C) {l : List (Vx V)} (hl : IsSPath M.G .b1 .b2 l)
    (hsub : pedges l ⊆ E ∆ C) :
    wsum r (pedges l) / 2 ≤ wsum r (pedges l ∩ E) := by
  obtain ⟨hCE, hCA, hmin⟩ := hC
  set γ := pedges l
  have hγE : γ ⊆ M.Eg := M.pedges_subset_Eg hl
  have hvalid : C ∆ γ ⊆ M.Eg := fun e he =>
    (Finset.mem_union.mp (Finset.symmDiff_subset_union he)).elim (fun h => hCE h) (fun h => hγE h)
  have hbd : bd (C ∆ γ) = A := by
    rw [bd_symmDiff, bd_pedges_path hl, ← Finset.bot_eq_empty, symmDiff_bot, hCA]
  have hle := hmin _ hvalid hbd
  have hdiff : γ \ C = γ ∩ E := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hg, hc⟩
      refine ⟨hg, ?_⟩
      rcases Finset.mem_symmDiff.mp (hsub hg) with h | h
      · exact h.1
      · exact absurd h.1 hc
    · rintro ⟨hg, he⟩
      refine ⟨hg, fun hc => ?_⟩
      rcases Finset.mem_symmDiff.mp (hsub hg) with h | h
      · exact h.2 hc
      · exact h.2 he
  unfold wsum at hle ⊢
  have h1 : ∑ e ∈ C ∆ γ, wt (r e) = ∑ e ∈ C \ γ, wt (r e) + ∑ e ∈ γ \ C, wt (r e) := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  have h2 := Finset.sum_inter_add_sum_sdiff C γ (fun e => wt (r e))
  have h3 := Finset.sum_inter_add_sum_sdiff γ C (fun e => wt (r e))
  rw [Finset.inter_comm γ C] at h3
  rw [hdiff] at h1 h3
  linarith

/-- **Proposition 3.6.** `P_fail ≤ ∑_{γ} ∏_{e ∈ γ} a_e` over the simple paths `γ` from `b1` to `b2`. -/
theorem pfail_le_paths (hM : M.WF) (r : Sym2 (Vx V) → ℝ) (hq : ∀ e ∈ M.Eg, 0 < M.q e ∧ M.q e < 1)
    (hr : M.Admissible r) :
    M.Pfail r ≤ ∑ l ∈ M.paths, lwt (fun e => aOf (M.q e)) l := by
  classical
  let filt : List (Vx V) → Finset (Finset (Sym2 (Vx V))) := fun l =>
    (pedges l).powerset.filter (fun S => (∑ e ∈ pedges l, wt (r e)) / 2 ≤ ∑ e ∈ S, wt (r e))
  have hincl : ∀ ω, (∃ C, M.IsMinimizer r (M.syn ω) C ∧ M.Fails ω C) →
      ∃ l ∈ M.paths, ∃ S ∈ filt l, S ⊆ M.Eset ω := by
    rintro ω ⟨C, hC, hfail⟩
    set E := M.Eset ω
    set R := E ∆ C
    have hRE : R ⊆ M.Eg := fun e he =>
      (Finset.mem_union.mp (Finset.symmDiff_subset_union he)).elim (fun h => M.Eset_subset ω h)
        (fun h => hC.1 h)
    have hbdEC : bd E = bd C := by rw [← M.syn_eq_bd hM, hC.2.1]
    have heven : ∀ v : V, Even (vdeg R (.det v)) := by
      intro v
      rw [← Nat.not_odd_iff_even, odd_vdeg_symmDiff, not_not]
      have := congrArg (fun s => v ∈ s) hbdEC
      simp only [mem_bd] at this
      rw [this]
    have hodd : Odd (vdeg R .b1) := by
      rw [odd_vdeg_symmDiff, ← M.flip_iff hM]
      intro h
      exact hfail h.symm
    obtain ⟨l, hl⟩ := exists_path_of_odd (fun e he => M.Eg_not_diag hM e (hRE he)) heven hodd
    have hlG : IsSPath M.G .b1 .b2 l :=
      ⟨hl.head, hl.last, hl.chain.imp (fun _ _ h => decGraph_mono hRE h), hl.nodup⟩
    have hsub : pedges l ⊆ R := fun e he => ledges_subset_of_chain hl.chain e (List.mem_toFinset.mp he)
    refine ⟨l, (M.mem_paths).mpr hlG, pedges l ∩ E, ?_, Finset.inter_subset_right⟩
    simp only [filt, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_left, M.half_weight hC hlG hsub⟩
  calc M.Pfail r
      ≤ Pr M.μ (fun ω => ∃ l ∈ M.paths, ∃ S ∈ filt l, S ⊆ M.Eset ω) := Pr_mono hM.noise hincl
    _ ≤ ∑ l ∈ M.paths, Pr M.μ (fun ω => ∃ S ∈ filt l, S ⊆ M.Eset ω) := Pr_exists_le hM.noise _ _
    _ ≤ ∑ l ∈ M.paths, ∑ S ∈ filt l, Pr M.μ (fun ω => S ⊆ M.Eset ω) :=
        Finset.sum_le_sum (fun l _ => Pr_exists_le hM.noise _ _)
    _ ≤ ∑ l ∈ M.paths, ∑ S ∈ filt l, ∏ e ∈ S, M.q e :=
        Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun S _ => M.Pr_subset_Eset_le hM S))
    _ ≤ ∑ l ∈ M.paths, ∏ e ∈ pedges l, aOf (M.q e) := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' := (M.mem_paths).mp hl
        have hsub := M.pedges_subset_Eg hl'
        exact tilt (pedges l) M.q r (fun e he => hq e (hsub he)) (fun e he => hr e (hsub he))
    _ = ∑ l ∈ M.paths, lwt (fun e => aOf (M.q e)) l := by
        apply Finset.sum_congr rfl
        intro l hl
        exact prod_pedges _ ((M.mem_paths).mp hl).nodup

end Model

/-- **Lemma 3.2.** If the edges at `b1` end in row `2`, the edges at `b2` in row `2d - 2`, and every edge
inside `V` changes the row by at most `2`, then every simple path from `b1` to `b2` has at least `d` edges. -/
theorem length_ge_of_rows (G : SimpleGraph (Vx V)) (row : V → ℤ) (d : ℕ)
    (h1 : ∀ v, G.Adj .b1 (.det v) → row v = 2) (h2 : ∀ v, G.Adj (.det v) .b2 → row v = 2 * d - 2)
    (h3 : ∀ u v, G.Adj (.det u) (.det v) → row v ≤ row u + 2) (hb12 : ¬ G.Adj .b1 .b2)
    {l : List (Vx V)} (hl : IsSPath G .b1 .b2 l) : d + 1 ≤ l.length := by
  -- the rows along a non-backtracking walk to `b2`
  have key : ∀ (rest : List (Vx V)) (x0 : Vx V) (v : V), NB G x0 (.det v :: rest) →
      2 * (d : ℤ) ≤ row v + 2 * rest.length := by
    intro rest
    induction rest with
    | nil => intro x0 v h; exact absurd h (by simp [NB])
    | cons y rest ih =>
      intro x0 v h
      cases rest with
      | nil =>
        obtain ⟨-, hadj, -, hy⟩ := h
        simp only [NB] at hy
        subst hy
        have := h2 v hadj
        simp only [List.length_cons, List.length_nil]
        omega
      | cons z rest' =>
        obtain ⟨-, hadj, -, hnb⟩ := h
        have hy := hnb.1
        obtain ⟨w, rfl⟩ : ∃ w, y = .det w := by
          cases y with
          | det w => exact ⟨w, rfl⟩
          | b1 => exact absurd hy (by simp)
          | b2 => exact absurd hy (by simp)
        have hw := ih (.det v) w hnb
        have hstep := h3 v w hadj
        simp only [List.length_cons] at hw ⊢
        omega
  match l, hl with
  | [x], hl =>
    have h1' := hl.head
    have h2' := hl.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1' h2'
    exact absurd (h1'.symm.trans h2') (by simp)
  | x :: y :: r, hl =>
    have hh := hl.head
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hc := hl.chain
    rw [List.isChain_cons_cons] at hc
    have hy1 : y ≠ .b1 := fun h => (List.nodup_cons.mp hl.nodup).1 (h ▸ List.mem_cons_self)
    have hy2 : y ≠ .b2 := fun h => hb12 (h ▸ hc.1)
    obtain ⟨v1, rfl⟩ : ∃ v1, y = .det v1 := by
      cases y with
      | det w => exact ⟨w, rfl⟩
      | b1 => exact absurd rfl hy1
      | b2 => exact absurd rfl hy2
    have hnb : NB G .b1 (.det v1 :: r) := by
      apply NB_of_path G .b1 (.det v1 :: r) hl.nodup hl.chain
      · simpa [List.getLast?_cons_cons] using hl.last
      · exact (List.nodup_cons.mp hl.nodup).1
      · exact List.cons_ne_nil _ _
    have := key r .b1 v1 hnb
    have hrow := h1 v1 hc.1
    simp only [List.length_cons]
    omega

/-- Finite geometric sums. -/
theorem sum_Ico_pow_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (d N : ℕ) (hd : 1 ≤ d) :
    ∑ n ∈ Finset.Ico d N, lam ^ (n - 1) ≤ lam ^ (d - 1) / (1 - lam) := by
  rcases le_or_gt N d with hN | hN
  · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty]
    exact div_nonneg (pow_nonneg h0 _) (by linarith)
  · rw [Finset.sum_Ico_eq_sum_range]
    have : ∀ k ∈ Finset.range (N - d), lam ^ (d + k - 1) = lam ^ (d - 1) * lam ^ k := by
      intro k _
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 _)
    rw [geom_sum_eq (ne_of_lt h1) (N - d)]
    have h1' : 0 < 1 - lam := by linarith
    have hre : (lam ^ (N - d) - 1) / (lam - 1) = (1 - lam ^ (N - d)) / (1 - lam) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hre]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 (N - d)]) h1'.le

namespace Model

variable (M : Model V O)

/-- **Proposition 3.6 with Lemma 4.1**, summed over the path lengths `L ≥ d`. -/
theorem pfail_le_geom (hM : M.WF) (r : Sym2 (Vx V) → ℝ) (hq : ∀ e ∈ M.Eg, 0 < M.q e ∧ M.q e < 1)
    (hr : M.Admissible r) {lam κ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x, M.G.Adj x .b2 → lam + aOf (M.q s(x, .b2)) ≤ κ)
    (hcrit : ∀ v : V, locSum M.G (fun e => aOf (M.q e)) lam (.det v) ≤ 1)
    (d : ℕ) (hd : 1 ≤ d) (hlen : ∀ l, IsSPath M.G .b1 .b2 l → d + 1 ≤ l.length) :
    M.Pfail r ≤ κ * locSum M.G (fun e => aOf (M.q e)) lam .b1 * (lam ^ (d - 1) / (1 - lam)) := by
  classical
  set a : Sym2 (Vx V) → ℝ := fun e => aOf (M.q e)
  have ha : ∀ e, 0 ≤ a e := fun e => mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  set S1 := locSum M.G a lam .b1
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun y _ => div_nonneg (ha _) (by linarith [ha s(.b1, y)]))
  set N := Fintype.card (Vx V)
  have hmaps : ∀ l ∈ M.paths, l.length - 1 ∈ Finset.range (N + 1) := by
    intro l hl
    have := ((M.mem_paths).mp hl).nodup.length_le_card
    rw [Finset.mem_range]
    omega
  refine le_trans (M.pfail_le_paths hM r hq hr) ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Finset.range (N + 1), ∑ l ∈ M.paths with l.length - 1 = n, lwt a l ≤
      if d ≤ n then κ * S1 * lam ^ (n - 1) else 0 := by
    intro n _
    have hshape : ∀ l ∈ M.paths.filter (fun l => l.length - 1 = n), IsSPath M.G .b1 .b2 l ∧
        l.length = n + 1 := by
      intro l hl
      rw [Finset.mem_filter] at hl
      have hp := (M.mem_paths).mp hl.1
      have hpos : 0 < l.length := List.length_pos_iff.mpr (fun h => by
        have := hp.head; rw [h] at this; simp at this)
      exact ⟨hp, by omega⟩
    split_ifs with hdn
    · exact criterion_paths M.G a ha hlam0 hκ0 hκ hcrit (M.not_adj_b1_b2 hM) n _ hshape
    · have : M.paths.filter (fun l => l.length - 1 = n) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        obtain ⟨hp, hlen'⟩ := hshape l hl
        have := hlen l hp
        omega
      rw [this, Finset.sum_empty]
  calc ∑ n ∈ Finset.range (N + 1), ∑ l ∈ M.paths with l.length - 1 = n, lwt a l
      ≤ ∑ n ∈ Finset.range (N + 1), if d ≤ n then κ * S1 * lam ^ (n - 1) else 0 := Finset.sum_le_sum hfib
    _ = κ * S1 * ∑ n ∈ Finset.Ico d (N + 1), lam ^ (n - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
        · intro n _
          rfl
    _ ≤ κ * S1 * (lam ^ (d - 1) / (1 - lam)) :=
        mul_le_mul_of_nonneg_left (sum_Ico_pow_le hlam0.le hlam1 d (N + 1) hd) (mul_nonneg hκ0 hS1)

end Model

end QEC
