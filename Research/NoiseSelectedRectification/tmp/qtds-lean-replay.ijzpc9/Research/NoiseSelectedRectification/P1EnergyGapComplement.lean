import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian energy-gap complement decay

This small analytic bridge is deliberately stated for an actual residual
energy, not for a field called `complementMass`.  If a literal region has a
positive residual-energy gap, its Gaussian likelihood is negligible after
division by every finite normal power.  A nonlinear P1 application still has
to prove the region, the gap, and the near-level coverage from its forward
map; none of those geometric facts is hidden in this module.
-/

namespace VPSP.P1EnergyGapComplement

open Filter Topology
open Asymptotics

noncomputable section

/-- Gaussian likelihood associated to a real residual energy. -/
def energyGapLikelihood (energy : α → ℝ) (epsilon : ℝ) (x : α) : ℝ :=
  Real.exp (-(energy x) / (2 * epsilon ^ 2))

/-- A literal residual-energy gap gives the pointwise Gaussian suppression
used in every global-complement argument. -/
theorem energyGapLikelihood_le
    {energy : α → ℝ} {delta epsilon : ℝ} (hepsilon : 0 < epsilon)
    {x : α} (hgap : delta ≤ energy x) :
    energyGapLikelihood energy epsilon x ≤
      Real.exp (-delta / (2 * epsilon ^ 2)) := by
  unfold energyGapLikelihood
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquotient : delta / (2 * epsilon ^ 2) ≤ energy x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right hgap hden.le
  calc
    -energy x / (2 * epsilon ^ 2) = -(energy x / (2 * epsilon ^ 2)) := by ring
    _ ≤ -(delta / (2 * epsilon ^ 2)) := neg_le_neg hquotient
    _ = -delta / (2 * epsilon ^ 2) := by ring

/-- A fixed positive energy gap beats every finite codimension rescaling as
the positive noise level vanishes.  This theorem has no chart, branch, or
summability hypothesis. -/
theorem rescaled_energyGap_tail_tendsto_zero
    {delta : ℝ} (hdelta : 0 < delta) (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ => Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hreference : Tendsto
      (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto
      (fun r : ℝ => r ^ q * Real.exp (-(delta / 2) * r ^ 2)) atTop (𝓝 0) := by
    have hrpow : Tendsto
        (fun r : ℝ => r ^ (q : ℝ) * Real.exp (-(delta / 2) * r ^ 2))
        atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (q : ℝ)) (by positivity : 0 < delta / 2)).tendsto_zero_of_tendsto hreference
    apply hrpow.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact congrArg (fun u : ℝ => u * Real.exp (-(delta / 2) * r ^ 2))
      (Real.rpow_natCast r q)
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply htail.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_ne : epsilon ≠ 0 := ne_of_gt hepsilon
  have hexp :
      Real.exp (-(delta / 2) * epsilon⁻¹ ^ 2) =
        Real.exp (-delta / (2 * epsilon ^ 2)) := by
    congr 1
    field_simp [hepsilon_ne]
  change epsilon⁻¹ ^ q * Real.exp (-(delta / 2) * epsilon⁻¹ ^ 2) =
    Real.exp (-delta / (2 * epsilon ^ 2)) / epsilon ^ q
  rw [hexp]
  rw [inv_pow]
  simp [div_eq_mul_inv, mul_comm]

end

end VPSP.P1EnergyGapComplement

#print axioms VPSP.P1EnergyGapComplement.energyGapLikelihood_le
#print axioms VPSP.P1EnergyGapComplement.rescaled_energyGap_tail_tendsto_zero
