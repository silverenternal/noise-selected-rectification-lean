import Research.NoiseSelectedRectification.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924
import Research.NoiseSelectedRectification.N1AffineClosedGridGqBudget20260924
import Research.NoiseSelectedRectification.N1AffineIntrinsicMeasureFinitenessFromBudget20260924
import Research.NoiseSelectedRectification.P2UniformCellIntegralBudget

/-!
# Literal downstream cell budget for the affine translated-raw law

This module instantiates the project's downstream indexed-budget API using
the already proved exact pair-owned physical masses.  The cell, pair index,
centre, volume measure, translated-raw density, tangent base and closed-grid
intrinsic density are unchanged across the implication.

The generic API carries a noise parameter.  The translated-raw affine weight
does not, so the resulting mass family is constant in that parameter.  This
is not a live selected-posterior budget.
-/

namespace VPSP.G1_2AffineLiteralDownstreamBudget20260924

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.N1AffinePointwiseWeightedIntrinsicReassembly20260924
open VPSP.N1AffineTangentGaussianIntrinsicGq20260924
open VPSP.N1AffineTangentGaussianPhysicalIntrinsicClosure20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineUniformNormalConstant20260924
open VPSP.N1AffineJointImageTangentBaseProducer20260924
open VPSP.N1AffineConcreteFibrewiseFullCylinder20260924
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

noncomputable section

/-- The exact physical mass consumed below.  The noise argument is present
only because the downstream budget API is parameterized by noise. -/
def affineTranslatedRawPairMass
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (_epsilon : ℝ) (p : ℕ × ℕ) : ℝ≥0∞ :=
  ∫⁻ z in affineTangentGaussianPhysicalPairCell
      qPhysical R A hnonescape hne p,
    affineExplicitFibrewisePhysicalWeight qPhysical z ∂volume

/-- The same-index tangent Gaussian budget produced by exact physical COV. -/
def affineTranslatedRawPairBudget
    (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) : ℝ≥0∞ :=
  affineUniformNormalDeterminantConstant R *
    ∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
      affineTangentGaussianEnvelope t ∂volume

theorem affineTranslatedRawPairMass_le_budget
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) (p : ℕ × ℕ) :
    affineTranslatedRawPairMass qPhysical R A hnonescape hne epsilon p ≤
      affineTranslatedRawPairBudget R A hnonescape hne p := by
  exact lintegral_affineTangentGaussianPhysicalPairCell_le
    qPhysical R hR A hnonescape hne p

/-- The literal affine `G_q` budget makes the exact same-pair downstream
budget finite. -/
theorem tsum_affineTranslatedRawPairBudget_ne_top
    (qIntrinsic : ℕ) (R : ℝ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' p : ℕ × ℕ, affineTranslatedRawPairBudget R A hnonescape hne p) ≠ ∞ := by
  rw [show (∑' p : ℕ × ℕ, affineTranslatedRawPairBudget R A hnonescape hne p) =
      affineUniformNormalDeterminantConstant R *
        ∑' p : ℕ × ℕ,
          ∫⁻ t in affineJointImageTangentBase A hnonescape hne p,
            affineTangentGaussianEnvelope t ∂volume by
    simp only [affineTranslatedRawPairBudget, ENNReal.tsum_mul_left]]
  apply ne_top_of_le_ne_top
    (ne_of_lt (ENNReal.mul_lt_top
      (affineUniformNormalDeterminantConstant_lt_top R)
      (intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget
        qIntrinsic (affineSheet_hasClosedGridIntrinsicGqBudget qIntrinsic))))
  exact mul_le_mul_left'
    (tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre
      qIntrinsic A hnonescape hne (fun _p => affineTangentGaussianEnvelope)
      (fun p s hs =>
        affineTangentGaussianEnvelope_le_affineGqDensity_actualZeroSlice
          qIntrinsic A hnonescape hne p s hs))
    (affineUniformNormalDeterminantConstant R)

/-- A concrete instance of the exact downstream budget API. -/
def affineTranslatedRawDownstreamBudgetSpec
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    P2UniformCellIntegralBudget.Spec (ℕ × ℕ) where
  epsilonMax := 1
  epsilonMax_pos := by norm_num
  budget := affineTranslatedRawPairBudget R A hnonescape hne
  budget_finite := tsum_affineTranslatedRawPairBudget_ne_top
    qIntrinsic R A hnonescape hne
  mass := affineTranslatedRawPairMass qPhysical R A hnonescape hne
  mass_le_budget := by
    intro epsilon _hepsilon _hsmall p
    exact affineTranslatedRawPairMass_le_budget
      qPhysical R hR A hnonescape hne epsilon p

/-- The generic finite-head conclusion now applies to the exact physical
pair masses rather than to a caller-supplied abstract budget. -/
theorem exists_finset_affineTranslatedRawPairMass_tail_lt
    (qIntrinsic : ℕ)
    (qPhysical : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ head : Finset (ℕ × ℕ), ∀ epsilon, 0 < epsilon → epsilon < 1 →
      (∑' p : {p // p ∉ head},
        affineTranslatedRawPairMass qPhysical R A hnonescape hne epsilon p) < δ := by
  simpa [affineTranslatedRawDownstreamBudgetSpec] using
    (P2UniformCellIntegralBudget.exists_finset_uniform_tail_lt
      (affineTranslatedRawDownstreamBudgetSpec
        qIntrinsic qPhysical R hR A hnonescape hne) hδ)

end
end VPSP.G1_2AffineLiteralDownstreamBudget20260924

#print axioms VPSP.G1_2AffineLiteralDownstreamBudget20260924.affineTranslatedRawPairMass_le_budget
#print axioms VPSP.G1_2AffineLiteralDownstreamBudget20260924.tsum_affineTranslatedRawPairBudget_ne_top
#print axioms VPSP.G1_2AffineLiteralDownstreamBudget20260924.affineTranslatedRawDownstreamBudgetSpec
#print axioms VPSP.G1_2AffineLiteralDownstreamBudget20260924.exists_finset_affineTranslatedRawPairMass_tail_lt
