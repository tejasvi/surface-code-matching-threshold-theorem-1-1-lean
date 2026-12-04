module

public import QEC.Circuit.Experiment2
public import QEC.Circuit.Chunks

@[expose] public section

/-!
# Theorem 1.1 for the memory experiment

`PfailExp d T B p r` is the failure probability of the memory experiment of §1 (distance `d`, `T` rounds, basis
`B`) under the noise of §1.2 at rate `p`, decoded as in §1.3 with weights `log((1 - r_e)/r_e)`: the probability, over
the faults, that some minimum-weight set of edges with boundary equal to the observed detectors (`physDet`) predicts
the logical flip wrongly (`physLog`). `thm11_circuit_of` proves Theorem 1.1 from the two computational ingredients:
the check of criterion (5.1) for the 58 node types and the checks on the representative instances.
-/

namespace QEC.Circ

open Finset

variable {d T : ℕ}

/-- The detectors equal to `1` in the experiment with faults `ω`. -/
noncomputable def physSyn (B : Basis) (ω : Config (fun ℓ : Loc d T => Out ℓ)) : Finset (Det d T B) :=
  univ.filter (fun v => physDet B ω v = true)

/-- **The failure probability of the memory experiment.** -/
noncomputable def PfailExp (d T : ℕ) (B : Basis) (p : ℝ) (r : Sym2 (Vx (Det d T B)) → ℝ) : ℝ :=
  Pr ((circ d T B).model p).μ (fun ω => ∃ C, ((circ d T B).model p).IsMinimizer r (physSyn B ω) C ∧
    ¬ (Odd (vdeg C .b1) ↔ physLog B ω = true))

theorem PfailExp_eq (B : Basis) (hT : 1 ≤ T) (p : ℝ) (r : Sym2 (Vx (Det d T B)) → ℝ) :
    PfailExp d T B p r = ((circ d T B).model p).Pfail r := by
  unfold PfailExp Model.Pfail
  congr 1
  funext ω
  have h1 : physSyn B ω = ((circ d T B).model p).syn ω := by
    ext v
    simp only [physSyn, Model.syn, Finset.mem_filter, Finset.mem_univ, true_and, physDet_eq B hT ω v,
      decide_eq_true_eq]
    rfl
  have h2 : (physLog B ω = true) ↔ ((circ d T B).model p).flip ω := by
    rw [physLog_eq B hT ω, decide_eq_true_eq]
    unfold Model.flip
    simp [circ, Circuit.model]
  simp only [h1, Model.Fails, h2]

/-- **Theorem 1.1 for the memory experiment** of §1, all odd `d ≥ 3`, `T ≥ 1`, both bases, from the two computational
ingredients (criterion check `hcheck`, representative checks `hR`). -/
theorem thm11_circuit_of (hcheck : ∀ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX, checkType thm11Params t = true)
    (B : Basis) (hR : RepChecks B) (d T : ℕ) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx (Det d T B)) → ℝ)
    (hr : ((circ d T B).model p).Admissible r) :
    PfailExp d T B p r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      PfailExp d T B p r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) := by
  rw [PfailExp_eq B hT p r]
  exact thm11_of_check _ hcheck (circ d T B) d T (by omega) (thm11Facts_circ hR hd3 hd hT) p hp0 hp r hr

theorem check_native : ∀ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX, checkType thm11Params t = true := by
  have h := checkAll_native
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h.1 t ht
  · exact h.2 t ht

theorem check_kernel : ∀ t ∈ QEC.Data.typesZ ++ QEC.Data.typesX, checkType thm11Params t = true := by
  have h := checkAll_kernel
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h.1 t ht
  · exact h.2 t ht

end QEC.Circ
