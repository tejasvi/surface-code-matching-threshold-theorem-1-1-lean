module

public import QEC.Decoder.Reduction
public import QEC.Criterion.TypeCheck

@[expose] public section

/-!
# Theorem 1.1 from the graph facts

`Circuit` is a fault model whose outcome probabilities are `p π(f)`. `Thm11Facts` collects the properties of the
decoding graph used in §5: the encoding of signatures by edges (Lemma 2.1(a,b)), the node types
(Corollary 2.4, as the multiset of `15 c_e` at each detector), `c_e ≤ 154/15` and `|N(b1)| ≤ (T+1)(d+1)/2`
(Lemma 2.1(e)), and the rows (Lemma 2.1(c,d)).

`thm11_of_check` proves the two bounds of Theorem 1.1 from these facts and from a passing check of
criterion (5.1) for a list of node types. `thm11_native` and `thm11_kernel` instantiate it with the 29 + 29 types
of `QEC.Data` and the `native_decide` resp. kernel proof of the check.
-/

namespace QEC

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A circuit-level fault model: an outcome `f` occurs with probability `p π(f)`. -/
structure Circuit (V : Type*) {L : Type*} (O : L → Type*) where
  /-- relative probability of each outcome (`1`, `1/3` or `1/15` in §1.2) -/
  π : (ℓ : L) → O ℓ → ℝ
  sig : (ℓ : L) → O ℓ → Finset V
  lg : (ℓ : L) → O ℓ → Bool
  edge : (ℓ : L) → O ℓ → Option (Sym2 (Vx V))

namespace Circuit

variable (Cc : Circuit V O)

/-- The fault model at physical error rate `p`. -/
def model (p : ℝ) : Model V O := ⟨fun ℓ o => p * Cc.π ℓ o, Cc.sig, Cc.lg, Cc.edge⟩

/-- The edge coefficient `c_e = ∑_{e(f) = e} π(f)`. -/
def c (e : Sym2 (Vx V)) : ℝ := ∑ ℓ, ∑ o, if Cc.edge ℓ o = some e then Cc.π ℓ o else 0

/-- The edges of the decoding graph (they do not depend on `p`). -/
def Eg : Finset (Sym2 (Vx V)) := (Cc.model 0).Eg

/-- The decoding graph. -/
def G : SimpleGraph (Vx V) := (Cc.model 0).G

instance : DecidableRel Cc.G.Adj := inferInstanceAs (DecidableRel (Cc.model 0).G.Adj)

theorem model_Eg (p : ℝ) : (Cc.model p).Eg = Cc.Eg := rfl
theorem model_G (p : ℝ) : (Cc.model p).G = Cc.G := rfl

theorem model_q (p : ℝ) (e : Sym2 (Vx V)) : (Cc.model p).q e = p * Cc.c e := by
  have h : (Cc.model p).q e = ∑ ℓ, ∑ o, if Cc.edge ℓ o = some e then p * Cc.π ℓ o else 0 := rfl
  rw [h, c, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  split_ifs <;> simp

end Circuit

/-- The facts about the decoding graph used in the proof of Theorem 1.1 (§5), for distance `d`, `T` rounds and a
list `tys` of node types (each type lists its edges as pairs `(15 c_e, u_e)`; `u_e` is a certificate value). -/
structure Thm11Facts (Cc : Circuit V O) (d T : ℕ) (tys : List (List (ℕ × ℕ))) : Prop where
  π_pos : ∀ ℓ o, 0 < Cc.π ℓ o
  π_sum : ∀ ℓ, ∑ o, Cc.π ℓ o ≤ 1
  sig_edge : ∀ ℓ o v, v ∈ Cc.sig ℓ o ↔ ∃ e, Cc.edge ℓ o = some e ∧ Vx.det v ∈ e
  lg_edge : ∀ ℓ o, Cc.lg ℓ o = true ↔ ∃ e, Cc.edge ℓ o = some e ∧ Vx.b1 ∈ e
  edge_diag : ∀ ℓ o e, Cc.edge ℓ o = some e → ¬ e.IsDiag
  edge_b12 : ∀ ℓ o, Cc.edge ℓ o ≠ some s(Vx.b1, Vx.b2)
  /-- Corollary 2.4: the coefficients `15 c_e` of the edges at each detector form one of the types. -/
  types : ∀ v : V, ∃ t ∈ tys,
    (univ.filter (Cc.G.Adj (.det v))).val.map (fun y => 15 * Cc.c s(.det v, y)) =
      ((t.map (fun e => (e.1 : ℝ)) : List ℝ) : Multiset ℝ)
  /-- Lemma 2.1(e) -/
  c_max : ∀ e ∈ Cc.Eg, Cc.c e ≤ 154 / 15
  /-- Lemma 2.1(e) -/
  nb1 : (#(univ.filter (Cc.G.Adj .b1)) : ℝ) ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2
  /-- Lemma 2.1(c,d) -/
  rows : ∃ row : V → ℤ, (∀ v, Cc.G.Adj .b1 (.det v) → row v = 2) ∧
    (∀ v, Cc.G.Adj (.det v) .b2 → row v = 2 * d - 2) ∧
    (∀ u v, Cc.G.Adj (.det u) (.det v) → row v ≤ row u + 2)

/-! ## Real-number lemmas (§5) -/

theorem aOf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : aOf x ≤ aOf y := by
  unfold aOf
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem aOf_nonneg (x : ℝ) : 0 ≤ aOf x := mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- `31 √p* ≥ 0.9997` at `p* = 13/12500`. -/
theorem lam_star : (9997 : ℝ) / 10000 ≤ 31 * Real.sqrt (13 / 12500) := by
  have h : (9997 : ℝ) / 310000 ≤ Real.sqrt (13 / 12500) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- `31 √p < 1` for `p ≤ p*`. -/
theorem lam_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 13 / 12500) : 31 * Real.sqrt p < 1 := by
  have h : Real.sqrt p < 1 / 31 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  linarith

/-- The term `a_e/(λ + a_e)` at `p`, `λ = 31√p`, is at most the term of (5.1) at `p*`, `λ = 0.9997` (§5.1). -/
theorem term_mono {p c : ℝ} (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (hc0 : 0 ≤ c) (hc1 : c * (13 / 12500) < 1) :
    aOf (p * c) / (31 * Real.sqrt p + aOf (p * c)) ≤
      aE (13 / 12500) c / (9997 / 10000 + aE (13 / 12500) c) := by
  set ps : ℝ := 13 / 12500
  have hps : 0 < ps := by norm_num
  have hpc : p * c < 1 := by nlinarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsps : 0 < Real.sqrt ps := Real.sqrt_pos.mpr hps
  set α := 2 * Real.sqrt (c / (1 - p * c))
  set αs := 2 * Real.sqrt (c / (1 - c * ps))
  have hα0 : 0 ≤ α := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hαs0 : 0 ≤ αs := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  -- `a_e = √p α`
  have ha : aOf (p * c) = Real.sqrt p * α := by
    unfold aOf
    have : p * c / (1 - p * c) = p * (c / (1 - p * c)) := by ring
    rw [this, Real.sqrt_mul hp0.le]
    ring
  have has : aE ps c = Real.sqrt ps * αs := by
    unfold aE
    have : c * ps / (1 - c * ps) = ps * (c / (1 - c * ps)) := by ring
    rw [this, Real.sqrt_mul hps.le]
    ring
  have h1 : aOf (p * c) / (31 * Real.sqrt p + aOf (p * c)) = α / (31 + α) := by
    rw [ha]
    have : 31 * Real.sqrt p + Real.sqrt p * α = Real.sqrt p * (31 + α) := by ring
    rw [this, mul_div_mul_left _ _ hsp.ne']
  have hαle : α ≤ αs := by
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left hc0 (by linarith)
    nlinarith
  have h2 : αs / (31 + αs) = aE ps c / (31 * Real.sqrt ps + aE ps c) := by
    rw [has]
    have : 31 * Real.sqrt ps + Real.sqrt ps * αs = Real.sqrt ps * (31 + αs) := by ring
    rw [this, mul_div_mul_left _ _ hsps.ne']
  have h3 : aE ps c / (31 * Real.sqrt ps + aE ps c) ≤ aE ps c / (9997 / 10000 + aE ps c) := by
    have hae : 0 ≤ aE ps c := by rw [has]; positivity
    apply div_le_div_of_nonneg_left hae (by positivity)
    linarith [lam_star]
  calc _ = α / (31 + α) := h1
    _ ≤ αs / (31 + αs) := div_add_mono (by norm_num) hα0 hαle
    _ = _ := h2
    _ ≤ _ := h3

/-- `a_max ≤ 6.4429 √p` for `p ≤ p*`. -/
theorem amax_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 13 / 12500) :
    aOf (154 / 15 * p) ≤ 64429 / 10000 * Real.sqrt p := by
  unfold aOf
  have hc : 154 / 15 * p < 1 := by nlinarith
  have : 154 / 15 * p / (1 - 154 / 15 * p) = p * (154 / 15 / (1 - 154 / 15 * p)) := by ring
  rw [this, Real.sqrt_mul hp0.le]
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hk : 2 * Real.sqrt (154 / 15 / (1 - 154 / 15 * p)) ≤ 64429 / 10000 := by
    have : Real.sqrt (154 / 15 / (1 - 154 / 15 * p)) ≤ 64429 / 20000 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  nlinarith

/-! ## Assembly (§5.2) -/

/-- **Theorem 1.1** from the graph facts and a passing check of (5.1) for the node types `tys`. -/
theorem thm11_of_check (tys : List (List (ℕ × ℕ))) (hcheck : ∀ t ∈ tys, checkType thm11Params t = true)
    (Cc : Circuit V O) (d T : ℕ) (hd : 1 ≤ d) (hF : Thm11Facts Cc d T tys)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx V) → ℝ) (hr : (Cc.model p).Admissible r) :
    (Cc.model p).Pfail r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      (Cc.model p).Pfail r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) := by
  set M := Cc.model p
  set lam := 31 * Real.sqrt p
  set amax := aOf (154 / 15 * p)
  have hlam0 : 0 < lam := by have := Real.sqrt_pos.mpr hp0; positivity
  have hlam1 : lam < 1 := lam_lt_one hp0.le hp
  have hcmaxp : 154 / 15 * p < 1 := by nlinarith
  -- well-formedness of the model
  have hWF : M.WF := by
    refine ⟨⟨fun ℓ o => mul_nonneg hp0.le (hF.π_pos ℓ o).le, fun ℓ => ?_⟩, hF.sig_edge, hF.lg_edge,
      hF.edge_diag, hF.edge_b12⟩
    simp only [M, Circuit.model]
    rw [← Finset.mul_sum]
    have := hF.π_sum ℓ
    nlinarith
  have hq : ∀ e, M.q e = p * Cc.c e := Cc.model_q p
  have hc0 : ∀ e, 0 ≤ Cc.c e := fun e => Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg
    (fun o _ => by split_ifs <;> [exact (hF.π_pos ℓ o).le; exact le_rfl]))
  have hcpos : ∀ e ∈ Cc.Eg, 0 < Cc.c e := by
    intro e he
    simp only [Circuit.Eg, Model.Eg, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨ℓ, o, h⟩ := he
    unfold Circuit.c
    have h1 : (if Cc.edge ℓ o = some e then Cc.π ℓ o else 0) ≤
        ∑ o', if Cc.edge ℓ o' = some e then Cc.π ℓ o' else 0 :=
      Finset.single_le_sum (f := fun o' => if Cc.edge ℓ o' = some e then Cc.π ℓ o' else 0)
        (fun o' _ => by split_ifs <;> [exact (hF.π_pos ℓ o').le; exact le_rfl]) (Finset.mem_univ o)
    have h2 : (∑ o', if Cc.edge ℓ o' = some e then Cc.π ℓ o' else 0) ≤
        ∑ ℓ', ∑ o', if Cc.edge ℓ' o' = some e then Cc.π ℓ' o' else 0 :=
      Finset.single_le_sum (f := fun ℓ' => ∑ o', if Cc.edge ℓ' o' = some e then Cc.π ℓ' o' else 0)
        (fun ℓ' _ => Finset.sum_nonneg (fun o' _ => by
          split_ifs <;> [exact (hF.π_pos ℓ' o').le; exact le_rfl])) (Finset.mem_univ ℓ)
    have h' : Cc.edge ℓ o = some e := h
    rw [if_pos h'] at h1
    linarith [hF.π_pos ℓ o]
  have hqE : ∀ e ∈ M.Eg, 0 < M.q e ∧ M.q e < 1 := by
    intro e he
    rw [hq]
    have := hcpos e he
    have := hF.c_max e he
    constructor
    · positivity
    · nlinarith
  -- κ = λ + a_max
  have hamax0 : 0 ≤ amax := aOf_nonneg _
  have haE : ∀ e ∈ M.Eg, aOf (M.q e) ≤ amax := by
    intro e he
    rw [hq]
    apply aOf_mono (mul_nonneg hp0.le (hc0 e)) _ hcmaxp
    have := hF.c_max e he
    nlinarith
  have hκ : ∀ x, M.G.Adj x .b2 → lam + aOf (M.q s(x, .b2)) ≤ lam + amax := by
    intro x hx
    linarith [haE _ hx.2]
  -- the criterion at every detector (§5.1)
  have hcrit : ∀ v : V, locSum M.G (fun e => aOf (M.q e)) lam (.det v) ≤ 1 := by
    intro v
    obtain ⟨t, ht, htype⟩ := hF.types v
    have hct := hcheck t ht
    let F : ℝ → ℝ := fun z => aOf (p * (z / 15)) / (lam + aOf (p * (z / 15)))
    have hsum : locSum M.G (fun e => aOf (M.q e)) lam (.det v) = (t.map (fun e => F e.1)).sum := by
      unfold locSum
      have h1 : ∀ y ∈ univ.filter (M.G.Adj (.det v)), aOf (M.q s(.det v, y)) / (lam + aOf (M.q s(.det v, y))) =
          F (15 * Cc.c s(.det v, y)) := by
        intro y _
        simp only [F, hq]
        congr 3 <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_eq_multiset_sum]
      rw [show (univ.filter (M.G.Adj (.det v))) = univ.filter (Cc.G.Adj (.det v)) from rfl]
      have hmm : Multiset.map (fun x => F (15 * Cc.c s(.det v, x))) (univ.filter (Cc.G.Adj (.det v))).val =
          Multiset.map F ((univ.filter (Cc.G.Adj (.det v))).val.map (fun y => 15 * Cc.c s(.det v, y))) := by
        rw [Multiset.map_map]
        rfl
      rw [hmm, htype, Multiset.map_coe, Multiset.sum_coe, List.map_map]
      rfl
    rw [hsum]
    have hbound := criterion_of_check thm11Params t (by decide) (by decide) (by decide) (by decide) hct
    simp only [thm11Params] at hbound
    push_cast at hbound
    refine le_trans (List.sum_le_sum ?_) hbound
    intro e he
    simp only [checkType, Bool.and_eq_true, List.all_eq_true] at hct
    have hok := hct.1 e he
    simp only [sqrtOK, thm11Params, Bool.and_eq_true, Nat.ble_eq] at hok
    have hn : (e.1 : ℝ) / 15 * (13 / 12500) < 1 := by
      have : (2 * e.1 * 13 + 1 : ℝ) ≤ 15 * 12500 := by exact_mod_cast hok.1
      nlinarith
    exact term_mono hp0 hp (by positivity) hn
  -- Lemma 3.2
  obtain ⟨row, hrow1, hrow2, hrow3⟩ := hF.rows
  have hlen : ∀ l, IsSPath M.G .b1 .b2 l → d + 1 ≤ l.length :=
    fun l hl => length_ge_of_rows M.G row d hrow1 hrow2 hrow3 (M.not_adj_b1_b2 hWF) hl
  -- Proposition 3.6 + Lemma 4.1
  have hmain := M.pfail_le_geom hWF r hqE hr hlam0 hlam1 (by linarith) hκ hcrit d hd hlen
  -- `κ Σ(b1) ≤ |N(b1)| a_max`
  have hS1 : (lam + amax) * locSum M.G (fun e => aOf (M.q e)) lam .b1 ≤
      ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * amax := by
    unfold locSum
    have hterm : ∀ y ∈ univ.filter (M.G.Adj .b1),
        aOf (M.q s(.b1, y)) / (lam + aOf (M.q s(.b1, y))) ≤ amax / (lam + amax) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      exact div_add_mono hlam0 (aOf_nonneg _) (haE _ hy.2.2)
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hpos : 0 < lam + amax := by linarith
    calc (lam + amax) * _ ≤ (lam + amax) * (#(univ.filter (M.G.Adj .b1)) * (amax / (lam + amax))) :=
          mul_le_mul_of_nonneg_left this hpos.le
      _ = #(univ.filter (M.G.Adj .b1)) * amax := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hF.nb1 hamax0
  have hgeom : 0 ≤ lam ^ (d - 1) / (1 - lam) := div_nonneg (pow_nonneg hlam0.le _) (by linarith)
  have hfirst : M.Pfail r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * amax * (lam ^ (d - 1) / (1 - lam)) :=
    le_trans hmain (mul_le_mul_of_nonneg_right hS1 hgeom)
  refine ⟨hfirst, le_trans hfirst ?_⟩
  -- `a_max ≤ 6.4429 √p = 6.4429 λ / 31`
  have hA := amax_le hp0 hp
  have hsq : Real.sqrt p = lam / 31 := by simp only [lam]; ring
  rw [hsq] at hA
  have hpow : lam ^ d = lam * lam ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hTd : 0 ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) := by positivity
  have hl1 : 0 < 1 - lam := by linarith
  rw [hpow]
  have hgeom' : 0 ≤ lam ^ (d - 1) := pow_nonneg hlam0.le _
  have key : ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * amax ≤
      104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) * lam := by
    have h1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2)
    nlinarith [mul_nonneg hTd hlam0.le]
  calc ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * amax * (lam ^ (d - 1) / (1 - lam))
      ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) * lam * (lam ^ (d - 1) / (1 - lam)) :=
        mul_le_mul_of_nonneg_right key (div_nonneg hgeom' hl1.le)
    _ = 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) * (lam * lam ^ (d - 1) / (1 - lam)) := by ring

/-- **Theorem 1.1** (version 2): the check of (5.1) by `native_decide`. -/
theorem thm11_native (Cc : Circuit V O) (d T : ℕ) (hd : 1 ≤ d)
    (hF : Thm11Facts Cc d T (Data.typesZ ++ Data.typesX))
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx V) → ℝ) (hr : (Cc.model p).Admissible r) :
    (Cc.model p).Pfail r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      (Cc.model p).Pfail r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) := by
  apply thm11_of_check _ _ Cc d T hd hF p hp0 hp r hr
  have h := checkAll_native
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h.1 t ht
  · exact h.2 t ht

/-- **Theorem 1.1** (version 3): the check of (5.1) by the kernel (`decide +kernel`). -/
theorem thm11_kernel (Cc : Circuit V O) (d T : ℕ) (hd : 1 ≤ d)
    (hF : Thm11Facts Cc d T (Data.typesZ ++ Data.typesX))
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx V) → ℝ) (hr : (Cc.model p).Admissible r) :
    (Cc.model p).Pfail r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      (Cc.model p).Pfail r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) := by
  apply thm11_of_check _ _ Cc d T hd hF p hp0 hp r hr
  have h := checkAll_kernel
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h.1 t ht
  · exact h.2 t ht

end QEC
