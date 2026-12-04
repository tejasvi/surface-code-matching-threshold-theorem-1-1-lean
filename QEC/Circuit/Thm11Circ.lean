module

public import QEC.Circuit.Assembly

@[expose] public section

/-!
# `Thm11Facts` for the circuit of §1, all odd `d ≥ 3`, `T ≥ 1`, both bases (given the representative checks)
-/

namespace QEC.Circ

open Finset

variable {d T : ℕ} {B : Basis}

/-- From a one-element signature list. -/
theorem sigList_single {f : Σ ℓ : Loc d T, Out ℓ} (hT : 1 ≤ T) (v : Det d T B) (hv : v ∈ sigOf B f.1 f.2)
    (hc : (sigOf B f.1 f.2).card = 1) :
    sigList d T B (desc f) = [(v.pos - (desc f).pt, v.lay - (desc f).base T)] := by
  have hlen := sig_card (B := B) hT f
  rw [hc] at hlen
  have hx := ((mem_sigOf_gen hT f v).mp hv).1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen.symm
  rw [ha] at hx ⊢
  rw [List.mem_singleton.mp hx]

/-- From a two-element signature list. -/
theorem sigList_pair {f : Σ ℓ : Loc d T, Out ℓ} (hT : 1 ≤ T) (u v : Det d T B) (huv : u ≠ v)
    (hu : u ∈ sigOf B f.1 f.2) (hv : v ∈ sigOf B f.1 f.2) (hc : (sigOf B f.1 f.2).card = 2) :
    ∃ a b : Pos × ℕ, sigList d T B (desc f) = [a, b] ∧
      ((a.1 = u.pos - (desc f).pt ∧ b.1 = v.pos - (desc f).pt) ∨
        (a.1 = v.pos - (desc f).pt ∧ b.1 = u.pos - (desc f).pt)) := by
  have hlen := sig_card (B := B) hT f
  rw [hc] at hlen
  have hxu := ((mem_sigOf_gen hT f u).mp hu)
  have hxv := ((mem_sigOf_gen hT f v).mp hv)
  match h : sigList d T B (desc f), hlen with
  | [a, b], _ =>
    rw [h] at hxu hxv
    refine ⟨a, b, rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu hxv
    have hne : (u.pos - (desc f).pt, u.lay - (desc f).base T) ≠ (v.pos - (desc f).pt, v.lay - (desc f).base T) := by
      intro he
      simp only [Prod.mk.injEq, sub_left_inj] at he
      exact huv (Det.ext' he.1 (by have := hxu.2; have := hxv.2; omega))
    rcases hxu.1 with h1 | h1 <;> rcases hxv.1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · left; rw [← h1, ← h2]; exact ⟨rfl, rfl⟩
    · right; rw [← h1, ← h2]; exact ⟨rfl, rfl⟩
    · exact absurd (h1.trans h2.symm) hne

theorem rowOf_add_sub (B : Basis) (p q : Pos) : rowOf B (p + (q - p)) = rowOf B q := by
  rw [show p + (q - p) = q by abel]

theorem edge_of_Eg {e : Sym2 (Vx (Det d T B))} (he : e ∈ (circ d T B).Eg) :
    ∃ f : Σ ℓ : Loc d T, Out ℓ, (circ d T B).edge f.1 f.2 = some e := by
  simp only [Circuit.Eg, Model.Eg, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨ℓ, o, h⟩ := he
  exact ⟨⟨ℓ, o⟩, h⟩

theorem adj_edge {x y : Vx (Det d T B)} (h : (circ d T B).G.Adj x y) :
    ∃ f : Σ ℓ : Loc d T, Out ℓ, (circ d T B).edge f.1 f.2 = some s(x, y) := edge_of_Eg h.2

/-- Lemma 2.1(c): the neighbours of `b1` are in row 2. -/
theorem row_b1 (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g)) (v : Det d T B)
    (hadj : (circ d T B).G.Adj .b1 (.det v)) : rowOf B v.pos = 2 := by
  obtain ⟨f, he⟩ := adj_edge hadj
  have hsp := edge_spec hT hall f.1 f.2
  have he' : edgeOf (sigOf B f.1 f.2) (lgOf B f.1 f.2) = some s(Vx.b1, Vx.det v) := he
  have hv : v ∈ sigOf B f.1 f.2 := (hsp.1 v).mpr ⟨_, he', Sym2.mem_mk_right _ _⟩
  have hl : lgOf B f.1 f.2 = true := hsp.2.1.mpr ⟨_, he', Sym2.mem_mk_left _ _⟩
  have hc := card_one_of_lg hT f (hall f) hl
  have hok := (hall f).2.2.2
  rw [sigList_single hT v hv hc, ← lgOf_desc, hl] at hok
  simpa [rowsOK, rowOf_add_sub] using hok

/-- Lemma 2.1(c): the neighbours of `b2` are in row `2d - 2`. -/
theorem row_b2 (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g)) (v : Det d T B)
    (hadj : (circ d T B).G.Adj (.det v) .b2) : rowOf B v.pos = 2 * d - 2 := by
  obtain ⟨f, he⟩ := adj_edge hadj
  have hsp := edge_spec hT hall f.1 f.2
  have he' : edgeOf (sigOf B f.1 f.2) (lgOf B f.1 f.2) = some s(Vx.det v, Vx.b2) := he
  have hv : v ∈ sigOf B f.1 f.2 := (hsp.1 v).mpr ⟨_, he', Sym2.mem_mk_left _ _⟩
  have hl : lgOf B f.1 f.2 = false := by
    cases h : lgOf B f.1 f.2
    · rfl
    · obtain ⟨e, he2, hb⟩ := hsp.2.1.mp h
      rw [he'] at he2; cases he2
      simp [Sym2.mem_iff] at hb
  have hc : (sigOf B f.1 f.2).card = 1 := by
    apply Finset.card_eq_one.mpr ⟨v, ?_⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu => ?_⟩
    obtain ⟨e, he2, hm⟩ := (hsp.1 u).mp hu
    rw [he'] at he2; cases he2
    simpa [Sym2.mem_iff] using hm
  have hok := (hall f).2.2.2
  rw [sigList_single hT v hv hc, ← lgOf_desc, hl] at hok
  simp only [rowsOK, Bool.false_eq_true, if_false, rowOf_add_sub] at hok
  omega

/-- Lemma 2.1(d): the ends of an edge inside `V` are at most two rows apart. -/
theorem row_step (hT : 1 ≤ T) (hall : ∀ g : Σ ℓ : Loc d T, Out ℓ, faultOK d T B (desc g)) (u v : Det d T B)
    (hadj : (circ d T B).G.Adj (.det u) (.det v)) : rowOf B v.pos ≤ rowOf B u.pos + 2 := by
  obtain ⟨f, he⟩ := adj_edge hadj
  have huv : u ≠ v := fun h => hadj.1 (by rw [h])
  have hsp := edge_spec hT hall f.1 f.2
  have he' : edgeOf (sigOf B f.1 f.2) (lgOf B f.1 f.2) = some s(Vx.det u, Vx.det v) := he
  have hu : u ∈ sigOf B f.1 f.2 := (hsp.1 u).mpr ⟨_, he', Sym2.mem_mk_left _ _⟩
  have hv : v ∈ sigOf B f.1 f.2 := (hsp.1 v).mpr ⟨_, he', Sym2.mem_mk_right _ _⟩
  have hc : (sigOf B f.1 f.2).card = 2 := by
    have h2 := card_le_two_of hT f (hall f)
    have : ({u, v} : Finset (Det d T B)) ⊆ sigOf B f.1 f.2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair huv] at this
    omega
  obtain ⟨a, b, hab, hcase⟩ := sigList_pair hT u v huv hu hv hc
  have hok := (hall f).2.2.2
  rw [hab] at hok
  simp only [rowsOK] at hok
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb, rowOf_add_sub, rowOf_add_sub] at hok <;> omega

theorem sec_props {p : Pos} (h : surf d p = B.sec) :
    p.1 % 2 = 0 ∧ p.2 % 2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2 * d ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * d ∧
      (B = .Z → ¬ XType p) ∧ (B = .X → XType p) := by
  unfold surf at h
  split_ifs at h with h1 h2 h3
  · cases B <;> simp [Basis.sec] at h
  · refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, ?_, fun _ => h3⟩
    intro hB; subst hB; simp [Basis.sec] at h
  · refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, fun _ => h3, ?_⟩
    intro hB; subst hB; simp [Basis.sec] at h
  · cases B <;> simp [Basis.sec] at h

/-- The index of a row-2 sector qubit along its row. -/
def rowIdx (B : Basis) (p : Pos) : ℕ := match B with
  | .Z => ((p.1 - 2) / 4).toNat
  | .X => (p.2 / 4).toNat

theorem card_row2_le (hd : d % 2 = 1) :
    #(univ.filter (fun v : Det d T B => rowOf B v.pos = 2)) ≤ (d + 1) / 2 * (T + 1) := by
  rw [← Finset.card_range ((d + 1) / 2), ← Finset.card_range (T + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun v => (rowIdx B v.pos, v.lay))
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    have hs := sec_props v.sec
    refine ⟨?_, Nat.lt_succ_of_le v.lay_le⟩
    cases B
    · simp only [rowOf] at hv
      have := hs.2.2.2.2.2.2.1 rfl
      simp only [XType, hv] at this
      simp only [rowIdx]
      omega
    · simp only [rowOf] at hv
      have := hs.2.2.2.2.2.2.2 rfl
      simp only [XType, hv] at this
      simp only [rowIdx]
      omega
  · intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hw
    simp only [Prod.mk.injEq] at hvw
    have hsv := sec_props v.sec
    have hsw := sec_props w.sec
    apply Det.ext' _ hvw.2
    cases B
    · simp only [rowOf] at hv hw
      have h1 := hsv.2.2.2.2.2.2.1 rfl
      have h2 := hsw.2.2.2.2.2.2.1 rfl
      simp only [XType, hv, hw] at h1 h2
      simp only [rowIdx] at hvw
      ext <;> omega
    · simp only [rowOf] at hv hw
      have h1 := hsv.2.2.2.2.2.2.2 rfl
      have h2 := hsw.2.2.2.2.2.2.2 rfl
      simp only [XType, hv, hw] at h1 h2
      simp only [rowIdx] at hvw
      ext <;> omega

theorem types_bound : ∀ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX, ∀ x ∈ t, x.1 ≤ 154 := by decide

/-- **`Thm11Facts` for the circuit of §1** (all odd `d ≥ 3`, `T ≥ 1`), from the representative checks. -/
theorem thm11Facts_circ (hR : RepChecks B) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T) :
    Thm11Facts (circ d T B) d T (QEC.Data.typesZ ++ QEC.Data.typesX) := by
  classical
  have hall := faultOK_all hR hd3 hd hT
  have hE := edgeEnc_circ hT hall
  have htypes : ∀ v : Det d T B, ∃ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX,
      (univ.filter ((circ d T B).G.Adj (Vx.det v))).val.map (fun y => 15 * (circ d T B).c s(Vx.det v, y)) =
        ((t.map (fun e => (e.1 : ℝ)) : List ℝ) : Multiset ℝ) := by
    intro v
    obtain ⟨t, ht, heq⟩ := types_all hR hd3 hd hT v
    refine ⟨t, ht, ?_⟩
    rw [typeMult_eq d T B v hE (fun f hf => desc_mem_itemsNear hT f (hall f) v hf)
      (fun f hf => key_eq hT hall f v hf)]
    have := congrArg (Multiset.map (fun n : ℕ => (n : ℝ))) heq
    simp only [Det.pos, Det.lay] at this
    rw [this, Multiset.map_coe, List.map_map]
    rfl
  refine ⟨fun ℓ o => ?_, fun ℓ => ?_, fun ℓ o v => (edge_spec hT hall ℓ o).1 v,
    fun ℓ o => (edge_spec hT hall ℓ o).2.1, fun ℓ o e he => (edge_spec hT hall ℓ o).2.2.1 e he,
    fun ℓ o => (edge_spec hT hall ℓ o).2.2.2, htypes, ?_, ?_, ?_⟩
  · -- π > 0
    show (0 : ℝ) < 1 / (ℓ.kind.nOut : ℝ)
    have := LocKind.nOut_pos ℓ.kind
    positivity
  · -- ∑ π ≤ 1
    show ∑ _o : Out ℓ, (1 / (ℓ.kind.nOut : ℝ)) ≤ 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := LocKind.nOut_pos ℓ.kind
    rw [mul_one_div, div_self (by positivity)]
  · -- c_e ≤ 154/15
    intro e he
    obtain ⟨f, hf⟩ := edge_of_Eg he
    have hne : (sigOf B f.1 f.2).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      have hf' : edgeOf (sigOf B f.1 f.2) (lgOf B f.1 f.2) = some e := hf
      unfold edgeOf at hf'
      rw [hn] at hf'
      simp at hf'
    obtain ⟨v, hv⟩ := hne
    have hedge := (circ d T B).edge_eq_other hE (f := f) hv
    rw [hf] at hedge
    cases hedge
    obtain ⟨t, ht, heq⟩ := htypes v
    have hy : (circ d T B).other v f ∈ univ.filter ((circ d T B).G.Adj (Vx.det v)) := by
      rw [(circ d T B).neighbors_eq hE v]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    have hmem : 15 * (circ d T B).c s(Vx.det v, (circ d T B).other v f) ∈
        ((t.map (fun e => (e.1 : ℝ)) : List ℝ) : Multiset ℝ) := by
      rw [← heq]
      exact Multiset.mem_map_of_mem _ hy
    rw [Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    have hb := types_bound t ht x hx
    have : (x.1 : ℝ) ≤ 154 := by exact_mod_cast hb
    linarith
  · -- |N(b1)| ≤ (T+1)(d+1)/2
    have hsub : univ.filter ((circ d T B).G.Adj Vx.b1) ⊆
        (univ.filter (fun v : Det d T B => rowOf B v.pos = 2)).image Vx.det := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      cases y with
      | det v =>
        exact Finset.mem_image_of_mem _ (by simp [row_b1 hT hall v hy])
      | b1 => exact absurd hy ((circ d T B).G.loopless.irrefl _)
      | b2 => exact absurd hy (Model.not_adj_b1_b2 _ ⟨⟨fun ℓ o => mul_nonneg (by norm_num) (by
          show (0 : ℝ) ≤ 1 / (ℓ.kind.nOut : ℝ); positivity), fun ℓ => by
          show ∑ _o : Out ℓ, (0 : ℝ) * (1 / (ℓ.kind.nOut : ℝ)) ≤ 1; simp⟩,
          fun ℓ o v => (edge_spec hT hall ℓ o).1 v, fun ℓ o => (edge_spec hT hall ℓ o).2.1,
          fun ℓ o e he => (edge_spec hT hall ℓ o).2.2.1 e he, fun ℓ o => (edge_spec hT hall ℓ o).2.2.2⟩)
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := card_row2_le (T := T) (B := B) hd
    have h3 : ((d + 1) / 2 * (T + 1) : ℕ) ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 := by
      have : ((d + 1) / 2 : ℕ) ≤ ((d : ℝ) + 1) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        have := Nat.div_mul_le_self (d + 1) 2
        exact_mod_cast this
      push_cast
      nlinarith [show (0 : ℝ) ≤ T by positivity]
    calc (#(univ.filter ((circ d T B).G.Adj Vx.b1)) : ℝ) ≤ ((d + 1) / 2 * (T + 1) : ℕ) := by
          exact_mod_cast h1.trans h2
      _ ≤ _ := h3
  · -- rows
    refine ⟨fun v => rowOf B v.pos, fun v hv => row_b1 hT hall v hv, fun v hv => ?_,
      fun u v huv => row_step hT hall u v huv⟩
    have := row_b2 hT hall v hv
    push_cast at this ⊢
    exact this

end QEC.Circ
