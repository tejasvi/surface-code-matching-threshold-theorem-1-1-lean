module

public import QEC.Checks.AllK
public import QEC.Circuit.Final

@[expose] public section

/-!
# Theorem 1.1, version 3 (kernel only)

Every computation is checked by the kernel (`decide +kernel`): the criterion (5.1) for the 58 node types
(`checkAll_kernel`) and the per-outcome and per-detector checks on the representative instances
(`repChecks_kernel`, from the modules `QEC.Checks.*`). Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace QEC.Circ

/-- **Theorem 1.1** (version 3): for the memory experiment of §1 with odd `d ≥ 3`, `T ≥ 1`, basis `B`, noise rate
`0 < p ≤ 1.04·10⁻³` and admissible weights, the failure probability is at most
`((T+1)(d+1)/2)·2√(c_max p/(1-c_max p))·λ^(d-1)/(1-λ) ≤ 0.104 (T+1)(d+1) λ^d/(1-λ)`, `λ = 31√p`, `c_max = 154/15`. -/
theorem thm11_circuit_kernel (B : Basis) (d T : ℕ) (hd3 : 3 ≤ d) (hd : d % 2 = 1) (hT : 1 ≤ T)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 13 / 12500) (r : Sym2 (Vx (Det d T B)) → ℝ)
    (hr : ((circ d T B).model p).Admissible r) :
    PfailExp d T B p r ≤ ((T : ℝ) + 1) * ((d : ℝ) + 1) / 2 * aOf (154 / 15 * p) *
        ((31 * Real.sqrt p) ^ (d - 1) / (1 - 31 * Real.sqrt p)) ∧
      PfailExp d T B p r ≤ 104 / 1000 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
        ((31 * Real.sqrt p) ^ d / (1 - 31 * Real.sqrt p)) :=
  thm11_circuit_of check_kernel B (repChecks_kernel B) d T hd3 hd hT p hp0 hp r hr

end QEC.Circ

#print axioms QEC.Circ.thm11_circuit_kernel
