import Research.NoiseSelectedRectification.P2TwoContactGaussianQuadraticUpper
import Research.NoiseSelectedRectification.P2TwoContactGaussianCutoffLower
import Research.NoiseSelectedRectification.P2TwoContactExteriorRatio
import Research.NoiseSelectedRectification.P2TwoContactThreeRegionDecomposition
import Research.NoiseSelectedRectification.P2ThreeRegionSelection

/-!
# Gaussian selection of the higher-order contact

The two fixed contact neighborhoods and their complement are an exact
partition of the actual Gaussian evidence.  The quadratic contribution is
`O(epsilon^(1/2))`, the quartic contribution has a positive
`epsilon^(1/4)` lower bound, and the exterior is exponentially negligible.
This module combines those already-established facts into the normalized
selection conclusion for this explicit two-contact model.
-/

namespace VPSP.P2TwoContactGaussianSelection

open MeasureTheory Set Filter Topology

noncomputable section

open VPSP.P2ThreeRegionSelection
open VPSP.P2TwoContactGaussianQuadraticUpper
open VPSP.P2TwoContactGaussianCutoffLower
open VPSP.P2TwoContactExteriorRatio
open VPSP.P2TwoContactThreeRegionDecomposition

def quadraticScaleConstant : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    ((Real.sqrt (256 / 6561 : ℝ))⁻¹ ^ ((2 : ℝ)⁻¹)) *
      P2HighOrderContactScaling.monomialConstant 2

theorem quadraticScaleConstant_nonneg : 0 ≤ quadraticScaleConstant := by
  unfold quadraticScaleConstant
  have hsqrt : 0 < Real.sqrt (256 / 6561 : ℝ) := by positivity
  exact mul_nonneg
    (mul_nonneg (by positivity)
      (Real.rpow_nonneg (inv_nonneg.mpr hsqrt.le) _))
    (le_of_lt (P2HighOrderContactScaling.monomialConstant_pos (by norm_num)))

theorem quadraticCutoffEvidence_nonneg (epsilon : ℝ) :
    0 ≤ quadraticCutoffEvidence epsilon := by
  unfold quadraticCutoffEvidence twoContactGaussianDensity
  exact setIntegral_nonneg measurableSet_Icc fun x _ =>
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (Real.exp_nonneg _)

theorem quarticCutoffEvidence_nonneg (epsilon : ℝ) :
    0 ≤ quarticCutoffEvidence epsilon := by
  unfold VPSP.P2TwoContactExteriorRatio.quarticCutoffEvidence
  exact setIntegral_nonneg measurableSet_Icc fun x _ =>
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (Real.exp_nonneg _)

theorem exteriorEvidence_nonneg (epsilon : ℝ) :
    0 ≤ exteriorEvidence epsilon := by
  unfold exteriorEvidence
  exact setIntegral_nonneg (measurableSet_Icc.union measurableSet_Icc).compl fun x _ =>
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (Real.exp_nonneg _)

theorem gaussian_quadratic_cutoff_evidence_le_scale {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    quadraticCutoffEvidence epsilon ≤
      quadraticScaleConstant * epsilon ^ ((2 : ℝ)⁻¹) := by
  rw [show quadraticScaleConstant * epsilon ^ ((2 : ℝ)⁻¹) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((epsilon / Real.sqrt (256 / 6561 : ℝ)) ^ ((2 : ℝ)⁻¹) *
          P2HighOrderContactScaling.monomialConstant 2) by
        have hsqrt : 0 < Real.sqrt (256 / 6561 : ℝ) := by positivity
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hepsilon) (inv_nonneg.mpr hsqrt.le)]
        unfold quadraticScaleConstant
        ring]
  exact gaussian_prior_zero_contact_cutoff_evidence_le hepsilon

theorem tendsto_quadraticCutoffEvidence_div_quarticCutoffEvidence_zero :
    Tendsto (fun epsilon : ℝ =>
      quadraticCutoffEvidence epsilon / quarticCutoffEvidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_quadratic_over_quartic_zero quadraticScaleConstant_nonneg quarticFloor_pos
  · filter_upwards with epsilon
    exact quadraticCutoffEvidence_nonneg epsilon
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact gaussian_quadratic_cutoff_evidence_le_scale hepsilon
  · have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 / 81 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 81))
    filter_upwards [self_mem_nhdsWithin, hsmall] with epsilon hepsilon hsmall
    simpa [quarticFloor, VPSP.P2TwoContactExteriorRatio.quarticCutoffEvidence, mul_assoc] using
      gaussian_one_contact_cutoff_mass_lower hepsilon hsmall.le

/-- For the explicit residual `x^2 (x - 1)^4` and fixed standard Gaussian
prior, the normalized evidence of the quartic cutoff tends to one as positive
noise vanishes. -/
theorem tendsto_quarticCutoffEvidence_div_totalEvidence_one :
    Tendsto (fun epsilon : ℝ => quarticCutoffEvidence epsilon / totalEvidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hselection := tendsto_normalized_quartic_mass_one
    (quadratic := quadraticCutoffEvidence) (quartic := quarticCutoffEvidence)
    (exterior := exteriorEvidence)
    (by filter_upwards with epsilon; exact quadraticCutoffEvidence_nonneg epsilon)
    (by
      have hsmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), epsilon < 1 / 81 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 81))
      filter_upwards [self_mem_nhdsWithin, hsmall] with epsilon hepsilon hsmall
      exact quartic_positive_of_lower quarticFloor_pos hepsilon
        (by simpa [quarticFloor, VPSP.P2TwoContactExteriorRatio.quarticCutoffEvidence, mul_assoc] using
          gaussian_one_contact_cutoff_mass_lower hepsilon hsmall.le))
    (by filter_upwards with epsilon; exact exteriorEvidence_nonneg epsilon)
    tendsto_quadraticCutoffEvidence_div_quarticCutoffEvidence_zero
    tendsto_exteriorEvidence_div_quarticCutoffEvidence_zero
  simpa [totalEvidence_eq_quadratic_add_quartic_add_exterior] using hselection

end

end VPSP.P2TwoContactGaussianSelection

#print axioms VPSP.P2TwoContactGaussianSelection.tendsto_quadraticCutoffEvidence_div_quarticCutoffEvidence_zero
#print axioms VPSP.P2TwoContactGaussianSelection.tendsto_quarticCutoffEvidence_div_totalEvidence_one
