module

public import QEC.Graph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Finite fault models (§1.2, §3)

Locations `ℓ : L` fail independently. A location takes the value `none` (no failure) or one outcome `o : O ℓ`,
with probability `μ ℓ o`; so the probability space is the finite product of the distributions `p1 μ ℓ`.
For the circuit of §1.2, `μ ℓ o = p π(o)`.

`Model` adds, for each outcome, its signature `sig` (detectors that change when it is the only failure), its
logical effect `lg`, and its edge `edge` in the decoding graph (§1.3). By linearity of the Pauli frame, the
detectors that equal `1` are the detectors in an odd number of signatures of the occurring outcomes (`syn`), and
the logical outcome flips iff an odd number of occurring outcomes flip it (`flip`).
-/

namespace QEC

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]

/-- A configuration: at each location, no failure (`none`) or one outcome. -/
abbrev Config (O : L → Type*) := (ℓ : L) → Option (O ℓ)

/-- The distribution of one location. -/
def p1 (μ : (ℓ : L) → O ℓ → ℝ) (ℓ : L) : Option (O ℓ) → ℝ
  | none => 1 - ∑ o, μ ℓ o
  | some o => μ ℓ o

/-- The product probability of a configuration. -/
def cprob (μ : (ℓ : L) → O ℓ → ℝ) (ω : Config O) : ℝ := ∏ ℓ, p1 μ ℓ (ω ℓ)

open scoped Classical in
/-- The probability of an event. -/
noncomputable def Pr (μ : (ℓ : L) → O ℓ → ℝ) (A : Config O → Prop) : ℝ :=
  ∑ ω ∈ univ.filter A, cprob μ ω

/-- `μ` is a family of sub-probability distributions on the outcomes. -/
structure IsNoise (μ : (ℓ : L) → O ℓ → ℝ) : Prop where
  nonneg : ∀ ℓ o, 0 ≤ μ ℓ o
  sum_le : ∀ ℓ, ∑ o, μ ℓ o ≤ 1

section Prob

variable {μ : (ℓ : L) → O ℓ → ℝ}

theorem p1_nonneg (hμ : IsNoise μ) (ℓ : L) : ∀ x, 0 ≤ p1 μ ℓ x
  | none => by simp only [p1]; linarith [hμ.sum_le ℓ]
  | some o => hμ.nonneg ℓ o

theorem sum_p1 (ℓ : L) : ∑ x, p1 μ ℓ x = 1 := by
  rw [Fintype.sum_option]
  simp [p1]

theorem cprob_nonneg (hμ : IsNoise μ) (ω : Config O) : 0 ≤ cprob μ ω :=
  Finset.prod_nonneg (fun ℓ _ => p1_nonneg hμ ℓ (ω ℓ))

theorem Pr_eq_sum_ite (A : Config O → Prop) [DecidablePred A] :
    Pr μ A = ∑ ω, if A ω then cprob μ ω else 0 := by
  classical
  rw [Pr, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  congr 1

theorem Pr_mono (hμ : IsNoise μ) {A B : Config O → Prop} (h : ∀ ω, A ω → B ω) : Pr μ A ≤ Pr μ B := by
  classical
  rw [Pr_eq_sum_ite, Pr_eq_sum_ite]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with ha hb
  · exact le_rfl
  · exact absurd (h ω ha) hb
  · exact cprob_nonneg hμ ω
  · exact le_rfl

/-- The union bound. -/
theorem Pr_exists_le (hμ : IsNoise μ) {ι : Type*} (I : Finset ι) (A : ι → Config O → Prop) :
    Pr μ (fun ω => ∃ i ∈ I, A i ω) ≤ ∑ i ∈ I, Pr μ (A i) := by
  classical
  simp_rw [Pr_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    rw [← Finset.add_sum_erase _ _ hi]
    simp only [hA, if_true]
    have : 0 ≤ ∑ x ∈ I.erase i, if A x ω then cprob μ ω else 0 :=
      Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact cprob_nonneg hμ ω; exact le_rfl])
    linarith
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact cprob_nonneg hμ ω; exact le_rfl])

/-- The probability that all outcomes of a finite set occur is at most the product of their probabilities
(distinct outcomes of one location exclude each other; distinct locations are independent). -/
theorem Pr_occ_le (hμ : IsNoise μ) (T : Finset (Σ ℓ, O ℓ)) :
    Pr μ (fun ω => ∀ f ∈ T, ω f.1 = some f.2) ≤ ∏ f ∈ T, μ f.1 f.2 := by
  classical
  let Tl : (ℓ : L) → Finset (O ℓ) := fun ℓ => univ.filter (fun o => (⟨ℓ, o⟩ : Σ ℓ, O ℓ) ∈ T)
  let F : (ℓ : L) → Option (O ℓ) → ℝ := fun ℓ x => if ∀ o ∈ Tl ℓ, x = some o then p1 μ ℓ x else 0
  have hstep : Pr μ (fun ω => ∀ f ∈ T, ω f.1 = some f.2) = ∏ ℓ, ∑ x, F ℓ x := by
    rw [Pr_eq_sum_ite, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [F]
    rw [Finset.prod_ite_zero]
    congr 1
    · apply propext
      constructor
      · intro h ℓ _ o ho
        exact h ⟨ℓ, o⟩ (by simpa [Tl] using ho)
      · intro h f hf
        exact h f.1 (mem_univ _) f.2 (by simpa [Tl] using hf)
  have hbound : ∀ ℓ, ∑ x, F ℓ x ≤ ∏ o ∈ Tl ℓ, μ ℓ o := by
    intro ℓ
    rcases (Tl ℓ).eq_empty_or_nonempty with h0 | ⟨o0, ho0⟩
    · simp only [F, h0, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
        Finset.prod_empty]
      rw [sum_p1]
    · by_cases hsingle : Tl ℓ = {o0}
      · have : ∀ x, F ℓ x = if x = some o0 then μ ℓ o0 else 0 := by
          intro x
          simp only [F, hsingle, Finset.mem_singleton, forall_eq]
          split_ifs with hx
          · subst hx; rfl
          · rfl
        simp only [this, hsingle, Finset.prod_singleton]
        rw [Finset.sum_ite_eq' univ (some o0) (fun _ => μ ℓ o0)]
        simp
      · obtain ⟨o1, ho1, hne⟩ : ∃ o1 ∈ Tl ℓ, o1 ≠ o0 := by
          by_contra hcon
          push_neg at hcon
          exact hsingle (Finset.eq_singleton_iff_unique_mem.mpr ⟨ho0, hcon⟩)
        have : ∀ x, F ℓ x = 0 := by
          intro x
          simp only [F]
          rw [if_neg]
          intro h
          have h0 := h o0 ho0
          have h1 := h o1 ho1
          rw [h0] at h1
          exact hne (Option.some.inj h1).symm
        simp only [this, Finset.sum_const_zero]
        exact Finset.prod_nonneg (fun o _ => hμ.nonneg ℓ o)
  rw [hstep]
  calc ∏ ℓ, ∑ x, F ℓ x ≤ ∏ ℓ, ∏ o ∈ Tl ℓ, μ ℓ o := by
        apply Finset.prod_le_prod₀
        · intro ℓ _
          apply Finset.sum_nonneg
          intro x _
          simp only [F]
          split_ifs
          · exact p1_nonneg hμ ℓ x
          · exact le_rfl
        · intro ℓ _
          exact hbound ℓ
    _ = ∏ f ∈ T, μ f.1 f.2 := by
        rw [Finset.prod_sigma']
        congr 1
        ext f
        simp [Tl]

end Prob

/-- A fault model with its decoding graph. -/
structure Model (V : Type*) {L : Type*} (O : L → Type*) where
  /-- probability of each outcome -/
  μ : (ℓ : L) → O ℓ → ℝ
  /-- detectors that change when the outcome is the only failure -/
  sig : (ℓ : L) → O ℓ → Finset V
  /-- whether the logical outcome changes when the outcome is the only failure -/
  lg : (ℓ : L) → O ℓ → Bool
  /-- the edge of the outcome (`none` for an empty signature) -/
  edge : (ℓ : L) → O ℓ → Option (Sym2 (Vx V))

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Model

variable (M : Model V O)

/-- Well-formedness: `μ` is a noise model, and the edges encode signatures and logical effects as in §1.3
(Lemma 2.1(a,b) for the circuit). -/
structure WF : Prop where
  noise : IsNoise M.μ
  sig_edge : ∀ ℓ o v, v ∈ M.sig ℓ o ↔ ∃ e, M.edge ℓ o = some e ∧ Vx.det v ∈ e
  lg_edge : ∀ ℓ o, M.lg ℓ o = true ↔ ∃ e, M.edge ℓ o = some e ∧ Vx.b1 ∈ e
  edge_diag : ∀ ℓ o e, M.edge ℓ o = some e → ¬ e.IsDiag
  edge_b12 : ∀ ℓ o, M.edge ℓ o ≠ some s(Vx.b1, Vx.b2)

/-- The edges of the decoding graph. -/
def Eg : Finset (Sym2 (Vx V)) := univ.filter (fun e => ∃ ℓ o, M.edge ℓ o = some e)

/-- The decoding graph. -/
def G : SimpleGraph (Vx V) := decGraph M.Eg

instance : DecidableRel M.G.Adj := inferInstanceAs (DecidableRel (decGraph M.Eg).Adj)

/-- The edge probability `q_e`: the total probability of the outcomes with edge `e`. -/
def q (e : Sym2 (Vx V)) : ℝ := ∑ ℓ, ∑ o, if M.edge ℓ o = some e then M.μ ℓ o else 0

/-- The edge of the outcome at `ℓ` in `ω`, if any. -/
def eOf (ω : Config O) (ℓ : L) : Option (Sym2 (Vx V)) := (ω ℓ).bind (M.edge ℓ)

/-- The number of locations whose outcome in `ω` has edge `e`. -/
def hits (ω : Config O) (e : Sym2 (Vx V)) : ℕ := #(univ.filter (fun ℓ => M.eOf ω ℓ = some e))

/-- `E(ω)`: the edges hit an odd number of times. -/
def Eset (ω : Config O) : Finset (Sym2 (Vx V)) := univ.filter (fun e => Odd (M.hits ω e))

/-- The detectors that equal `1`. -/
def syn (ω : Config O) : Finset V :=
  univ.filter (fun v => Odd #(univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ v ∈ M.sig ℓ o)))

/-- Whether the logical outcome flips. -/
def flip (ω : Config O) : Prop := Odd #(univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ M.lg ℓ o = true))

theorem eOf_eq_some {ω : Config O} {ℓ : L} {e : Sym2 (Vx V)} :
    M.eOf ω ℓ = some e ↔ ∃ o, ω ℓ = some o ∧ M.edge ℓ o = some e := by
  simp [eOf, Option.bind_eq_some_iff]

/-- Counting parity: locations whose outcome has an edge with property `P`, versus edges of `E(ω)` with `P`. -/
theorem odd_card_iff (ω : Config O) (P : Sym2 (Vx V) → Prop) [DecidablePred P] :
    Odd #(univ.filter (fun ℓ => ∃ e, M.eOf ω ℓ = some e ∧ P e)) ↔ Odd #((M.Eset ω).filter P) := by
  classical
  have hfib : #(univ.filter (fun ℓ => ∃ e, M.eOf ω ℓ = some e ∧ P e)) =
      ∑ e ∈ univ.filter P, M.hits ω e := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ℓ => (M.eOf ω ℓ).getD s(.b1, .b1))
      (t := univ.filter P)]
    · apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mem_filter] at he
      unfold hits
      congr 1
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', he', -⟩, hg⟩
        rw [he'] at hg
        simp only [Option.getD_some] at hg
        rw [he', hg]
      · intro h
        refine ⟨⟨e, h, he.2⟩, ?_⟩
        rw [h]
        rfl
    · intro ℓ hℓ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hℓ ⊢
      obtain ⟨e, he, hP⟩ := hℓ
      rw [he]
      exact hP
  rw [hfib, Finset.odd_sum_iff_odd_card_odd]
  congr! 2
  ext e
  simp [Eset, and_comm]

theorem syn_eq_bd (hM : M.WF) (ω : Config O) : M.syn ω = bd (M.Eset ω) := by
  ext v
  rw [mem_bd]
  simp only [syn, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := M.odd_card_iff ω (fun e => Vx.det v ∈ e)
  have hset : univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ v ∈ M.sig ℓ o) =
      univ.filter (fun ℓ => ∃ e, M.eOf ω ℓ = some e ∧ Vx.det v ∈ e) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hM.sig_edge, eOf_eq_some]
    constructor
    · rintro ⟨o, ho, e, he, hv⟩
      exact ⟨e, ⟨o, ho, he⟩, hv⟩
    · rintro ⟨e, ⟨o, ho, he⟩, hv⟩
      exact ⟨o, ho, e, he, hv⟩
  rw [hset, h]
  rfl

theorem flip_iff (hM : M.WF) (ω : Config O) : M.flip ω ↔ Odd (vdeg (M.Eset ω) .b1) := by
  have h := M.odd_card_iff ω (fun e => Vx.b1 ∈ e)
  have hset : univ.filter (fun ℓ => ∃ o, ω ℓ = some o ∧ M.lg ℓ o = true) =
      univ.filter (fun ℓ => ∃ e, M.eOf ω ℓ = some e ∧ Vx.b1 ∈ e) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hM.lg_edge, eOf_eq_some]
    constructor
    · rintro ⟨o, ho, e, he, hv⟩
      exact ⟨e, ⟨o, ho, he⟩, hv⟩
    · rintro ⟨e, ⟨o, ho, he⟩, hv⟩
      exact ⟨o, ho, e, he, hv⟩
  unfold flip
  rw [hset, h]
  rfl

theorem mem_Eset_exists {ω : Config O} {e : Sym2 (Vx V)} (he : e ∈ M.Eset ω) :
    ∃ ℓ o, ω ℓ = some o ∧ M.edge ℓ o = some e := by
  simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨ℓ, hℓ⟩ : (univ.filter (fun ℓ => M.eOf ω ℓ = some e)).Nonempty := by
    rw [← Finset.card_pos]
    exact he.pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eOf_eq_some] at hℓ
  obtain ⟨o, ho, he'⟩ := hℓ
  exact ⟨ℓ, o, ho, he'⟩

theorem Eset_subset (ω : Config O) : M.Eset ω ⊆ M.Eg := by
  intro e he
  obtain ⟨ℓ, o, -, he'⟩ := M.mem_Eset_exists he
  simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨ℓ, o, he'⟩

theorem Eg_not_diag (hM : M.WF) : ∀ e ∈ M.Eg, ¬ e.IsDiag := by
  intro e he
  simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨ℓ, o, h⟩ := he
  exact hM.edge_diag ℓ o e h

theorem not_adj_b1_b2 (hM : M.WF) : ¬ M.G.Adj .b1 .b2 := by
  rintro ⟨-, h⟩
  simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨ℓ, o, h⟩ := h
  exact hM.edge_b12 ℓ o h

theorem q_eq_sum (e : Sym2 (Vx V)) :
    M.q e = ∑ f ∈ univ.filter (fun f : Σ ℓ, O ℓ => M.edge f.1 f.2 = some e), M.μ f.1 f.2 := by
  rw [Finset.sum_filter, q, ← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- **Lemma 3.4.** `Pr(S ⊆ E) ≤ ∏_{e ∈ S} q_e`. -/
theorem Pr_subset_Eset_le (hM : M.WF) (S : Finset (Sym2 (Vx V))) :
    Pr M.μ (fun ω => S ⊆ M.Eset ω) ≤ ∏ e ∈ S, M.q e := by
  classical
  let F : Sym2 (Vx V) → Finset (Σ ℓ, O ℓ) := fun e => univ.filter (fun f => M.edge f.1 f.2 = some e)
  -- union bound over the choice of one occurring outcome per edge
  have hincl : ∀ ω, S ⊆ M.Eset ω → ∃ g ∈ S.pi F, ∀ e (he : e ∈ S), ω (g e he).1 = some (g e he).2 := by
    intro ω hS
    have hch : ∀ e ∈ S, ∃ f ∈ F e, ω f.1 = some f.2 := by
      intro e he
      obtain ⟨ℓ, o, ho, he'⟩ := M.mem_Eset_exists (hS he)
      exact ⟨⟨ℓ, o⟩, by simp [F, he'], ho⟩
    choose g hgF hgω using hch
    exact ⟨g, Finset.mem_pi.mpr hgF, hgω⟩
  calc Pr M.μ (fun ω => S ⊆ M.Eset ω)
      ≤ Pr M.μ (fun ω => ∃ g ∈ S.pi F, ∀ e (he : e ∈ S), ω (g e he).1 = some (g e he).2) :=
        Pr_mono hM.noise hincl
    _ ≤ ∑ g ∈ S.pi F, Pr M.μ (fun ω => ∀ e (he : e ∈ S), ω (g e he).1 = some (g e he).2) :=
        Pr_exists_le hM.noise _ _
    _ ≤ ∑ g ∈ S.pi F, ∏ x ∈ S.attach, M.μ (g x.1 x.2).1 (g x.1 x.2).2 := by
        apply Finset.sum_le_sum
        intro g hg
        rw [Finset.mem_pi] at hg
        let gg : {x // x ∈ S} → Σ ℓ, O ℓ := fun x => g x.1 x.2
        have hinj : Set.InjOn gg ↑(S.attach) := by
          intro x _ y _ hxy
          have hx := hg x.1 x.2
          have hy := hg y.1 y.2
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have : (gg x) = (gg y) := hxy
          simp only [gg] at this
          rw [this] at hx
          exact Subtype.ext (Option.some.inj (hx.symm.trans hy))
        have hev : ∀ ω : Config O, (∀ e (he : e ∈ S), ω (g e he).1 = some (g e he).2) ↔
            ∀ f ∈ S.attach.image gg, ω f.1 = some f.2 := by
          intro ω
          constructor
          · intro h f hf
            obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hf
            exact h x.1 x.2
          · intro h e he
            exact h (gg ⟨e, he⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
        calc Pr M.μ (fun ω => ∀ e (he : e ∈ S), ω (g e he).1 = some (g e he).2)
            = Pr M.μ (fun ω => ∀ f ∈ S.attach.image gg, ω f.1 = some f.2) := by
              unfold Pr
              congr 1
              ext ω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hev ω
          _ ≤ ∏ f ∈ S.attach.image gg, M.μ f.1 f.2 := Pr_occ_le hM.noise _
          _ = ∏ x ∈ S.attach, M.μ (g x.1 x.2).1 (g x.1 x.2).2 := Finset.prod_image hinj
    _ = ∏ e ∈ S, ∑ f ∈ F e, M.μ f.1 f.2 := (Finset.prod_sum S F (fun _ f => M.μ f.1 f.2)).symm
    _ = ∏ e ∈ S, M.q e := by
        apply Finset.prod_congr rfl
        intro e _
        rw [q_eq_sum]

end Model

end QEC
