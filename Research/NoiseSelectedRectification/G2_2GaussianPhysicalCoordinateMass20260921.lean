import Research.NoiseSelectedRectification.G2_2RefinedCellActualCOVTransport20260921
import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility

/-!
# ENNReal Gaussian mass transport on a refined C¹-window cell

The real-valued actual-cell COV formula can be lifted to the nonnegative
extended-real mass used by the normal-tube charge bridge.  Integrability is
kept explicit: a C¹ agreement window supplies the geometric formula, but does
not by itself provide a countable-cell Gaussian envelope.
-/

namespace VPSP.G2_2GaussianPhysicalCoordinateMass20260921

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2RefinedCellActualCOVTransport20260921

noncomputable section

/-- Under the actual inverse COV hypotheses, the Gaussian-compatible physical
mass of a refined cell equals the ENNReal coordinate mass with its live
Jacobian.  This is the exact `hCOV` shape consumed by the normal-tube bridge,
with both fixed-cell integrability obligations displayed explicitly. -/
theorem lintegral_refinedSubcell_gaussianPhysical_eq_coordinate
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (hcell : MeasurableSet cell)
    (hsource : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source)
    (window : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hwindow : ∀ z ∈ cell,
      euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * data.gaussianWeight z) *
        residualGaussianLikelihood data epsilon z) cell volume)
    (hcoordinate_int :
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      IntegrableOn (fun w =>
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)) volume) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫⁻ z in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight z) *
        residualGaussianLikelihood data epsilon z) ∂volume) =
      ∫⁻ w in e ⁻¹' ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x) '' cell), ENNReal.ofReal
        (|(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w)))) ∂volume := by
  dsimp only
  let density : NSRSAmbient d → ℝ := fun z =>
    (prior.normalizingConstant * data.gaussianWeight z) *
      residualGaussianLikelihood data epsilon z
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let coordinateDensity : NSRSAmbient d → ℝ := fun w =>
    |(fderiv ℝ (fun v => Xi (e v)) w).det| * density (Xi (e w))
  have hdensity_nonneg : ∀ z, 0 ≤ density z := by
    intro z
    dsimp [density, residualGaussianLikelihood, NSRSFibreSkeleton.gaussianWeight]
    exact mul_nonneg
      (mul_nonneg prior.normalizingConstant_pos.le (Real.exp_nonneg _))
      (Real.exp_nonneg _)
  have hcoordinate_nonneg : ∀ w, 0 ≤ coordinateDensity w := by
    intro w
    exact mul_nonneg (abs_nonneg _) (hdensity_nonneg _)
  have hreal : (∫ z in cell, density z ∂volume) =
      ∫ w in e ⁻¹' ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x) '' cell), coordinateDensity w ∂volume := by
    simpa only [density, Xi, e, coordinateDensity] using
      integralOn_refinedSubcell_eq_euclideanInverseCOV_of_coordinate_window
        data hclean x cell hcell hsource window hwindow htarget hagree hc1 density
  have hleft : ENNReal.ofReal (∫ z in cell, density z ∂volume) =
      ∫⁻ z in cell, ENNReal.ofReal (density z) ∂volume :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hphysical_int
      (Filter.Eventually.of_forall hdensity_nonneg)
  have hright : ENNReal.ofReal (∫ w in e ⁻¹'
      ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x) '' cell), coordinateDensity w ∂volume) =
      ∫⁻ w in e ⁻¹' ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x) '' cell), ENNReal.ofReal (coordinateDensity w) ∂volume :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcoordinate_int
      (Filter.Eventually.of_forall hcoordinate_nonneg)
  rw [← hleft, hreal, hright]

end
end VPSP.G2_2GaussianPhysicalCoordinateMass20260921

#print axioms VPSP.G2_2GaussianPhysicalCoordinateMass20260921.lintegral_refinedSubcell_gaussianPhysical_eq_coordinate
