module

public import QEC.Thm11.Main

@[expose] public section

/-!
# The type of a detector from the outcomes whose signature contains it

For a circuit whose edges encode the signatures (`EdgeEnc`), the neighbours of a detector `v` are the other ends of
the edges of the outcomes `f` with `v ∈ σ(f)`, and `c_{s(v,y)}` is the sum of `π(f)` over those outcomes with other
end `y` (`neighbors_eq`, `coef_eq`, `types_mult_eq`). Any finite set of outcomes containing all `f` with `v ∈ σ(f)`
can be used (`types_mult_eq_of_subset`).
-/

namespace QEC

open Finset

variable {L : Type*} [Fintype L] [DecidableEq L] {O : L → Type*} [∀ ℓ, Fintype (O ℓ)] [∀ ℓ, DecidableEq (O ℓ)]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges encode the signatures and are not loops. -/
structure EdgeEnc (Cc : Circuit V O) : Prop where
  sig_edge : ∀ ℓ o v, v ∈ Cc.sig ℓ o ↔ ∃ e, Cc.edge ℓ o = some e ∧ Vx.det v ∈ e
  edge_diag : ∀ ℓ o e, Cc.edge ℓ o = some e → ¬ e.IsDiag

namespace Circuit

variable (Cc : Circuit V O)

open Classical in
/-- The other end of the edge of `f` at the detector `v` (junk if `v ∉ σ(f)`). -/
noncomputable def other (v : V) (f : Σ ℓ, O ℓ) : Vx V :=
  if h : ∃ e, Cc.edge f.1 f.2 = some e ∧ Vx.det v ∈ e then Sym2.Mem.other (Classical.choose_spec h).2
  else Vx.det v

theorem edge_eq_other {v : V} {f : Σ ℓ, O ℓ} (hE : EdgeEnc Cc) (hv : v ∈ Cc.sig f.1 f.2) :
    Cc.edge f.1 f.2 = some s(Vx.det v, Cc.other v f) := by
  classical
  have h : ∃ e, Cc.edge f.1 f.2 = some e ∧ Vx.det v ∈ e := (hE.sig_edge _ _ _).mp hv
  unfold other
  rw [dif_pos h, Sym2.other_spec]
  exact (Classical.choose_spec h).1

theorem other_ne {v : V} {f : Σ ℓ, O ℓ} (hE : EdgeEnc Cc) (hv : v ∈ Cc.sig f.1 f.2) :
    Cc.other v f ≠ Vx.det v := by
  intro h
  have he := Cc.edge_eq_other hE hv
  rw [h] at he
  exact hE.edge_diag _ _ _ he (Sym2.mk_isDiag_iff.mpr rfl)

/-- The outcomes whose signature contains `v`. -/
def hits (v : V) : Finset (Σ ℓ, O ℓ) := univ.filter (fun f => v ∈ Cc.sig f.1 f.2)

theorem neighbors_eq (hE : EdgeEnc Cc) (v : V) :
    univ.filter (Cc.G.Adj (Vx.det v)) = (Cc.hits v).image (Cc.other v) := by
  classical
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image, hits]
  constructor
  · rintro ⟨hne, hmem⟩
    simp only [Circuit.Eg, Model.Eg, mem_filter, mem_univ, true_and] at hmem
    obtain ⟨ℓ, o, he⟩ := hmem
    have he' : Cc.edge ℓ o = some s(Vx.det v, y) := he
    have hv : v ∈ Cc.sig ℓ o := (hE.sig_edge _ _ _).mpr ⟨_, he', Sym2.mem_mk_left _ _⟩
    refine ⟨⟨ℓ, o⟩, hv, ?_⟩
    have h2 := Cc.edge_eq_other (f := ⟨ℓ, o⟩) hE hv
    rw [he'] at h2
    have := Option.some.inj h2
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h1, h⟩
    · exact h.symm
    · rw [← h1]; exact h.symm
  · rintro ⟨f, hv, rfl⟩
    refine ⟨(Cc.other_ne hE hv).symm, ?_⟩
    simp only [Circuit.Eg, Model.Eg, mem_filter, mem_univ, true_and]
    exact ⟨f.1, f.2, Cc.edge_eq_other hE hv⟩

theorem coef_eq (hE : EdgeEnc Cc) (v : V) (y : Vx V) (hy : y ∈ (Cc.hits v).image (Cc.other v)) :
    Cc.c s(Vx.det v, y) = ∑ f ∈ (Cc.hits v).filter (fun f => Cc.other v f = y), Cc.π f.1 f.2 := by
  classical
  unfold Circuit.c
  rw [Finset.sum_sigma', Finset.univ_sigma_univ, Finset.sum_filter, hits, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Cc.edge f.1 f.2 = some s(Vx.det v, y)
  · have hv : v ∈ Cc.sig f.1 f.2 := (hE.sig_edge _ _ _).mpr ⟨_, hf, Sym2.mem_mk_left _ _⟩
    have h2 := Cc.edge_eq_other hE hv
    rw [hf] at h2
    have hy' : Cc.other v f = y := by
      have := Option.some.inj h2
      rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h1, h⟩
      · exact h.symm
      · rw [← h1]; exact h.symm
    simp [hf, hv, hy']
  · simp only [hf, if_false]
    by_cases hv : v ∈ Cc.sig f.1 f.2
    · have hy' : Cc.other v f ≠ y := fun hy' => hf (hy' ▸ Cc.edge_eq_other hE hv)
      simp [hv, hy']
    · simp [hv]

/-- **The multiset of a detector type** from the outcomes hitting it. -/
theorem types_mult_eq (hE : EdgeEnc Cc) (v : V) (g : ℝ → ℝ) :
    (univ.filter (Cc.G.Adj (Vx.det v))).val.map (fun y => g (Cc.c s(Vx.det v, y))) =
      ((Cc.hits v).image (Cc.other v)).val.map
        (fun y => g (∑ f ∈ (Cc.hits v).filter (fun f => Cc.other v f = y), Cc.π f.1 f.2)) := by
  rw [Cc.neighbors_eq hE v]
  apply Multiset.map_congr rfl
  intro y hy
  rw [Cc.coef_eq hE v y hy]

/-- The same with any finite set `N` of outcomes containing all outcomes hitting `v`. -/
theorem types_mult_eq_of_subset (hE : EdgeEnc Cc) (v : V) (g : ℝ → ℝ) (N : Finset (Σ ℓ, O ℓ))
    (hN : ∀ f, v ∈ Cc.sig f.1 f.2 → f ∈ N) :
    (univ.filter (Cc.G.Adj (Vx.det v))).val.map (fun y => g (Cc.c s(Vx.det v, y))) =
      ((N.filter (fun f => v ∈ Cc.sig f.1 f.2)).image (Cc.other v)).val.map
        (fun y => g (∑ f ∈ (N.filter (fun f => v ∈ Cc.sig f.1 f.2)).filter (fun f => Cc.other v f = y),
          Cc.π f.1 f.2)) := by
  have hset : N.filter (fun f => v ∈ Cc.sig f.1 f.2) = Cc.hits v := by
    ext f
    simp only [mem_filter, hits, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hN f h, h⟩⟩
  rw [hset]
  exact Cc.types_mult_eq hE v g

end Circuit

end QEC
