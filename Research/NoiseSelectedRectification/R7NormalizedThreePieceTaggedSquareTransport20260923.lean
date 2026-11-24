import Research.NoiseSelectedRectification.R7PhysicalRawThreePieceReassembly20260923
import Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923

/-!
# R7 normalized finite three-piece tagged-square transport

This atom applies the checked global physical normalizer to the exact finite
three-piece raw tagged-square transport.  It retains a Borel normal window and
strictly positive finite square annulus, and makes no unbounded coordinate-law
or total-variation assertion.
-/
namespace VPSP.R7NormalizedThreePieceTaggedSquareTransport20260923

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7PhysicalRawThreePieceReassembly20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
noncomputable section

/-- The normalized physical posterior, restricted to the exact source
preimage of a Borel normal and finite three-piece square window, transports
through normal skew and tagged square coordinates to the two certified nonzero
target branches, scaled by the verified physical normalizer. -/
theorem map_squareSignJointMap_map_r7NormalizedThreePieceSquarePreimage_eq_normalizerInv_smul_twoTaggedBranches
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalPosteriorMeasure L beta).restrict
          (r7SourceThreePieceSquarePreimage L beta J a b))) =
      r7PhysicalNormalizerInv L beta •
        (Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) +
          Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b)) := by
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw]
  rw [Measure.restrict_smul, Measure.map_smul, Measure.map_smul]
  rw [map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches
    L beta J hJ a b ha hab]

end
end VPSP.R7NormalizedThreePieceTaggedSquareTransport20260923

#print axioms VPSP.R7NormalizedThreePieceTaggedSquareTransport20260923.map_squareSignJointMap_map_r7NormalizedThreePieceSquarePreimage_eq_normalizerInv_smul_twoTaggedBranches
