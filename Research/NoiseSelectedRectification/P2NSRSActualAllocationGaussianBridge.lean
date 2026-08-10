import Research.NoiseSelectedRectification.P2NSRSActualTubeAllocation
import Research.NoiseSelectedRectification.P2NSRSGaussianDensityPrior

/-!
# Gaussian-compatible prior on the one promoted physical allocation

This is the concrete N2 wiring node.  It binds the actual, epsilon-independent
promoted allocation to the exact Gaussian-density conversion already proved
for arbitrary measurable regions.  It adds neither a second allocation nor a
posterior proxy.  In particular, it does not claim the still-open nonlinear
Hausdorff/coarea estimate that would dominate these right-hand sides by the
single intrinsic `G_q` budget.
-/

namespace VPSP.P2NSRSActualAllocationGaussianBridge

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSActualTubeAllocation
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- Evidence conversion on one literal promoted allocation cell.  The cell is
definitionally the one passed to the actual-posterior assembly adapter. -/
theorem promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (epsilon : ℝ) (n : ℕ) :
    (∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
      residualGaussianLikelihood data epsilon x ∂mu) =
      ∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
        (prior.normalizingConstant * data.gaussianWeight x) *
          residualGaussianLikelihood data epsilon x ∂volume := by
  apply GaussianPriorCompatibility.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
  exact (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell_measurable epsilon n

/-- The corresponding bounded-Lipschitz numerator conversion on that exact
same cell.  Later selection estimates must use this theorem and the evidence
theorem above together, not two independently chosen covers. -/
theorem promotedAllocatedCell_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data mu)
    (test : NSRSAmbient d → ℝ) (epsilon : ℝ) (n : ℕ) :
    (∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
      test x * residualGaussianLikelihood data epsilon x ∂mu) =
      ∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
        (prior.normalizingConstant * data.gaussianWeight x) *
          (test x * residualGaussianLikelihood data epsilon x) ∂volume := by
  apply GaussianPriorCompatibility.setIntegral_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
  exact (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell_measurable epsilon n

/-- Definitional guard: the cells used in the two prior conversions are the
original promoted Borel cells, rather than a Gaussian-specific refinement. -/
theorem gaussianBridge_cell_eq_promotedAllocatedCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (epsilon : ℝ) (n : ℕ) :
    (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n =
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n :=
  promotedPhysicalTubeAllocation_cell data hclean howner hnonescape hne epsilon n

/-- The concrete finite-dimensional standard Gaussian now instantiates the
same-cell conversion and is a genuine probability measure.  This is the N2
prior actually available to the future local normal-coordinate estimate. -/
theorem standardGaussian_promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (epsilon : ℝ) (n : ℕ) :
    (∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
      residualGaussianLikelihood data epsilon x ∂
        gaussianDensityPrior data (standardGaussianNormalizingConstant d)) =
      ∫ x in (promotedPhysicalTubeAllocation data hclean howner hnonescape hne).cell epsilon n,
        (standardGaussianNormalizingConstant d * data.gaussianWeight x) *
          residualGaussianLikelihood data epsilon x ∂volume := by
  exact promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume
    hclean howner hnonescape hne (standardGaussianDensityPriorCompatibility data) epsilon n

end

end VPSP.P2NSRSActualAllocationGaussianBridge

#print axioms VPSP.P2NSRSActualAllocationGaussianBridge.promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume
#print axioms VPSP.P2NSRSActualAllocationGaussianBridge.promotedAllocatedCell_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
#print axioms VPSP.P2NSRSActualAllocationGaussianBridge.gaussianBridge_cell_eq_promotedAllocatedCell
#print axioms VPSP.P2NSRSActualAllocationGaussianBridge.standardGaussian_promotedAllocatedCell_residualGaussianLikelihood_eq_gaussianWeighted_volume
