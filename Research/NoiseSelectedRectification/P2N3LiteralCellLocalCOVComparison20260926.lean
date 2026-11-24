import Research.NoiseSelectedRectification.P2N3LiteralPosteriorPhysicalCellMassBridge20260926
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

/-!
# Local COV comparison for a literal promoted posterior cell

This theorem applies the actual Gaussian likelihood and live-Jacobian COV to
the part of a promoted cell covered by one genuine inverse-coordinate image.
The uncovered off-fibre part is deliberately not discarded.
-/

namespace VPSP.P2N3LiteralCellLocalCOVComparison20260926

open MeasureTheory Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseCOV
open VPSP.P2NSRSEuclideanLocalGaussianCOV

noncomputable section

/-- The covered portion of an actual promoted cell is charged by the *live*
Jacobian Gaussian COV integral. This has no cell-to-image coverage premise:
the intersection states exactly which portion has been controlled. -/
theorem literalPromotedCell_inter_localInverseImage_likelihood_le_liveCOV
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (μ : Measure (NSRSAmbient d)) [IsProbabilityMeasure μ]
    (prior : GaussianPriorCompatibility data μ)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : MeasurableSet C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    (∫ z in (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n) ∩
        (Xi '' C), residualGaussianLikelihood data ε z ∂μ) ≤
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data ε (Xi (e w))) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let cellImage : Set (NSRSAmbient d) :=
    Set.inter (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
      (Xi '' C)
  have hInt : Integrable (residualGaussianLikelihood data ε) μ := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood μ (measurable_residualEnergy data hclean)
      (residualEnergy_nonneg data) hε
  have hNonneg : 0 ≤ᵐ[μ.restrict (Xi '' C)]
      residualGaussianLikelihood data ε :=
    Filter.Eventually.of_forall (fun z =>
      (residualGaussianLikelihood_nonneg_le_one data hε z).1)
  have hSub : cellImage ≤ᵐ[μ] (Xi '' C) :=
    Filter.Eventually.of_forall (fun _ hz => hz.2)
  have hMono :
      (∫ z in cellImage, residualGaussianLikelihood data ε z ∂μ) ≤
        ∫ z in Xi '' C, residualGaussianLikelihood data ε z ∂μ :=
    setIntegral_mono_set hInt.integrableOn hNonneg hSub
  change (∫ z in cellImage, residualGaussianLikelihood data ε z ∂μ) ≤ _
  exact hMono.trans (le_of_eq
    (integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
      hclean prior x C hC htarget hagree hc1 ε))

end
end VPSP.P2N3LiteralCellLocalCOVComparison20260926

#print axioms VPSP.P2N3LiteralCellLocalCOVComparison20260926.literalPromotedCell_inter_localInverseImage_likelihood_le_liveCOV
