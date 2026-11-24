import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedCountableImageAssembly20260927

/-! The two explicit chart images are kept in different summands.  Both
branches retain the owner indices of the original selected allocation. -/

namespace VPSP.N3PeriodicTaggedJointSelectedImage20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitSheetOriginalAllocationCOVBridge20260927
open VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedOriginalAllocationCOVBridge20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCountableImageAssembly20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedLabelCharge20260927
open VPSP.N2PeriodicSharpSheetSelectedBudget20260927
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

abbrev TaggedCoordinate := (ℝ × ℝ) ⊕ (ℝ × ℝ)
abbrev TaggedOwner := ℕ ⊕ ℕ

/-- A left owner is an original selected sheet owner; a right owner is an
original isolated subunion owner.  The tags prohibit cross-chart overlap. -/
def taggedOwnerImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    TaggedOwner → Set TaggedCoordinate
  | .inl n => Sum.inl '' (nonlinearSheetChart ''
      originalSelectedOpenSheetCell hnonescape hne n)
  | .inr n => Sum.inr '' (isolatedCOVChart ''
      originalIsolatedOwnerPairCell hnonescape hne n)

def taggedJointImage
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) : Set TaggedCoordinate :=
  ⋃ i : TaggedOwner, taggedOwnerImage hnonescape hne i

def taggedCoordinatePosteriorDensity (epsilon : ℝ) : TaggedCoordinate → ℝ
  | .inl w => nonlinearSheetCoordinatePosteriorDensity epsilon w
  | .inr w => isolatedCOVCoordinatePosteriorDensity epsilon w

/-- The joint image has exactly the two selected chart images, each under
its own tag. -/
theorem taggedJointImage_eq_branches
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    taggedJointImage hnonescape hne =
      (Sum.inl '' (⋃ n : ℕ, nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n)) ∪
      (Sum.inr '' (isolatedCOVChart ''
        originalSelectedIsolatedPairSet hnonescape hne)) := by
  rw [taggedJointImage]
  simp only [Set.iUnion_sum, taggedOwnerImage, ← Set.image_iUnion,
    originalIsolatedOwnerPairCell_union_eq]

/-- Finite-noise evidence on the tagged image, evaluated branchwise with
its native Lebesgue measure. The normalizer is the same on both branches. -/
def taggedJointImageEvidence
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ((∑' n : ℕ, ∫ w in nonlinearSheetChart ''
      originalSelectedOpenSheetCell hnonescape hne n,
      taggedCoordinatePosteriorDensity epsilon (.inl w)) +
     (∑' n : ℕ, ∫ w in isolatedCOVChart ''
      originalIsolatedOwnerPairCell hnonescape hne n,
      taggedCoordinatePosteriorDensity epsilon (.inr w)))

/-- Exact identity with the original physical selected sheet owner cells
and the original isolated physical subunion. -/
theorem taggedJointImageEvidence_eq_original
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) :
    taggedJointImageEvidence hnonescape hne epsilon =
      standardGaussianNormalizingConstant 2 *
        ((∑' n : ℕ, ∫ z in periodicSelectedSheetCell hnonescape hne n,
          periodicPosteriorDensity epsilon z) +
         ∫ z in originalSelectedIsolatedPairSet hnonescape hne,
          periodicPosteriorDensity epsilon z) := by
  unfold taggedJointImageEvidence
  simp only [taggedCoordinatePosteriorDensity]
  congr 1
  congr 1
  · apply tsum_congr
    intro n
    exact (originalSelectedSheetCell_posterior_integral_eq_nonlinearImage
      hnonescape hne n epsilon).symm
  · rw [originalIsolatedOwnerPairCell_image_integral_tsum hnonescape hne epsilon]
    exact (originalSelectedIsolatedPairSet_posterior_integral_eq_explicitImage
      hnonescape hne epsilon).symm

/-- The two previously established finite-noise budgets apply once each to
the tagged image: first order for the sheet and second order for the
isolated subunion. -/
theorem taggedJointImageEvidence_le_first_second_order
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    taggedJointImageEvidence hnonescape hne epsilon ≤
      standardGaussianNormalizingConstant 2 *
        (epsilon * periodicSharpSheetGaussianBudget) +
      (powerShellConstant 2 *
        (16 * ((2 * gaussianPDFReal 0 1 0) *
          (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
            ∑' i : ℕ, periodicIsolatedGaussianBudget i))) + 512) *
        epsilon ^ 2 := by
  have hs := originalSelectedSheet_nonlinearImage_tsum_mass_le_sharpBudget
    hnonescape hne hepsilon
  have hi := originalIsolatedOwnerPairCell_image_tsum_rankTwo
    hnonescape hne hepsilon
  unfold taggedJointImageEvidence
  simp only [taggedCoordinatePosteriorDensity]
  calc
    standardGaussianNormalizingConstant 2 *
      ((∑' n : ℕ, ∫ w in nonlinearSheetChart ''
        originalSelectedOpenSheetCell hnonescape hne n,
        nonlinearSheetCoordinatePosteriorDensity epsilon w) +
       (∑' n : ℕ, ∫ w in isolatedCOVChart ''
        originalIsolatedOwnerPairCell hnonescape hne n,
        isolatedCOVCoordinatePosteriorDensity epsilon w)) =
      standardGaussianNormalizingConstant 2 *
        (∑' n : ℕ, ∫ w in nonlinearSheetChart ''
          originalSelectedOpenSheetCell hnonescape hne n,
          nonlinearSheetCoordinatePosteriorDensity epsilon w) +
      standardGaussianNormalizingConstant 2 *
        (∑' n : ℕ, ∫ w in isolatedCOVChart ''
          originalIsolatedOwnerPairCell hnonescape hne n,
          isolatedCOVCoordinatePosteriorDensity epsilon w) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs
      (standardGaussianNormalizingConstant_pos 2).le) hi

end
end VPSP.N3PeriodicTaggedJointSelectedImage20260927

#print axioms VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImage_eq_branches
#print axioms VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence_eq_original
#print axioms VPSP.N3PeriodicTaggedJointSelectedImage20260927.taggedJointImageEvidence_le_first_second_order
