import Research.NoiseSelectedRectification.G2_2ENNRealPullbackInterface20260921

/-!
# Euclidean inverse-coordinate mass to normal×tangent product mass

The live C¹ inverse-COV atom produces an ENNReal integral on a Euclidean
coordinate preimage.  This file gives the measure-level route to the frozen
normal×tangent product integral: a measurable map with an equality of its
*restricted pushforward* and equality of the two densities on the Euclidean
coordinate cell.  No equality between the two cells is needed.
-/

namespace VPSP.G2_2EuclideanCoordinateProductPullback20260921

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2ENNRealPullbackInterface20260921

noncomputable section

/-- The same bridge with caller-selected normal and tangent measures.  This is
the form consumed by the cylindrical normal-domain charge theorem. -/
theorem lintegral_euclideanCoordinate_eq_normalTangentProduct_of_map_restrict_eq
    {E N T : Type*}
    [MeasurableSpace E] [MeasurableSpace N] [MeasurableSpace T]
    (euclideanMeasure : Measure E) (normalMeasure : Measure N) (tangentMeasure : Measure T)
    (euclideanCell : Set E) (productCell : Set (N × T))
    (transport : E → N × T)
    (euclideanWeight : E → ℝ≥0∞) (productWeight : N × T → ℝ≥0∞)
    (heuclideanCell : MeasurableSet euclideanCell)
    (htransport : Measurable transport)
    (hproductWeight : Measurable productWeight)
    (hpushforward : Measure.map transport (euclideanMeasure.restrict euclideanCell) =
      (normalMeasure.prod tangentMeasure).restrict productCell)
    (hweight : ∀ w ∈ euclideanCell,
      euclideanWeight w = productWeight (transport w)) :
    ∫⁻ w in euclideanCell, euclideanWeight w ∂euclideanMeasure =
      ∫⁻ p in productCell, productWeight p ∂(normalMeasure.prod tangentMeasure) := by
  symm
  exact setLIntegral_eq_setLIntegral_of_map_restrict_eq
    euclideanMeasure (normalMeasure.prod tangentMeasure) transport euclideanCell productCell
    productWeight euclideanWeight heuclideanCell htransport hproductWeight hpushforward hweight

end
end VPSP.G2_2EuclideanCoordinateProductPullback20260921

#print axioms VPSP.G2_2EuclideanCoordinateProductPullback20260921.lintegral_euclideanCoordinate_eq_normalTangentProduct_of_map_restrict_eq
