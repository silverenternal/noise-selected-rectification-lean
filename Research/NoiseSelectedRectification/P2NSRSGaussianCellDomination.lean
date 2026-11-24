import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression
namespace VPSP.P2NSRSGaussianCellDomination
open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open scoped ENNReal
noncomputable section
/-- On every measurable allocation cell, the Gaussian-weighted residual
likelihood is bounded in lintegral by the same Gaussian weight.  This is the
maximal cell estimate available without an intrinsic `G_q` comparison. -/
theorem lintegral_gaussianWeighted_residual_le_weight
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (c : ℝ) (hc : 0 ≤ c) (cell : Set (NSRSAmbient d))
    (hcell : MeasurableSet cell) :
    (∫⁻ x in cell, ENNReal.ofReal
      (c * data.gaussianWeight x * residualGaussianLikelihood data epsilon x)) ≤
      ∫⁻ x in cell, ENNReal.ofReal (c * data.gaussianWeight x) := by
  apply lintegral_mono_ae
  filter_upwards with x
  have hw : 0 ≤ data.gaussianWeight x := by
    unfold NSRSFibreSkeleton.gaussianWeight
    exact Real.exp_nonneg _
  obtain ⟨hl, hu⟩ := residualGaussianLikelihood_nonneg_le_one data hepsilon x
  apply ENNReal.ofReal_le_ofReal
  have hprod : data.gaussianWeight x * residualGaussianLikelihood data epsilon x ≤ data.gaussianWeight x :=
    by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hu hw)
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hprod hc)
#print axioms lintegral_gaussianWeighted_residual_le_weight
end
end VPSP.P2NSRSGaussianCellDomination
