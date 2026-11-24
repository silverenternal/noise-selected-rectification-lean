import Research.NoiseSelectedRectification.G2_2NormalTubeSameCellChargeBridge20260921

/-!
# Minimal ENNReal mass-pullback interface for G2-2

The real-valued inverse-chart COV theorem is insufficient for G2-2's normal
product mass: it has a different codomain (`ENNReal`) and a caller-selected
product measure.  This atom isolates the exact additional datum that converts
such a coordinate calculation into a physical mass equality: equality of the
restricted pushforward measure, plus equality of the two densities on the
coordinate cell.
-/

namespace VPSP.G2_2ENNRealPullbackInterface20260921

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A restricted pushforward identity and a density pullback identity imply the
required `ENNReal` change-of-variables formula.  This is deliberately generic:
the source measure may be an arbitrary product measure, so neither a smooth
real COV formula nor chart target containment can manufacture this premise. -/
theorem setLIntegral_eq_setLIntegral_of_map_restrict_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : X → Y)
    (coordinateCell : Set X) (physicalCell : Set Y)
    (physicalWeight : Y → ℝ≥0∞) (coordinateWeight : X → ℝ≥0∞)
    (hcoordinateCell : MeasurableSet coordinateCell)
    (hT : Measurable T)
    (hphysicalWeight : Measurable physicalWeight)
    (hmap : Measure.map T (μ.restrict coordinateCell) = ν.restrict physicalCell)
    (hweight : ∀ p ∈ coordinateCell,
      coordinateWeight p = physicalWeight (T p)) :
    ∫⁻ y in physicalCell, physicalWeight y ∂ν =
      ∫⁻ p in coordinateCell, coordinateWeight p ∂μ := by
  rw [← hmap, lintegral_map hphysicalWeight hT]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hcoordinateCell] with p hp
  exact (hweight p hp).symm

/-- The exact two-premise interface needed to fill the `hCOV` slot in the
normal-tube charge bridge.  Here `κ` is normally `mu.prod nu` and `T` is the
chosen normal/tangent coordinate realization. -/
def HasENNRealCellPullback
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Measure X) (ν : Measure Y) (T : X → Y)
    (coordinateCell : Set X) (physicalCell : Set Y)
    (physicalWeight : Y → ℝ≥0∞) (coordinateWeight : X → ℝ≥0∞) : Prop :=
  Measurable T ∧ Measurable physicalWeight ∧
  Measure.map T (κ.restrict coordinateCell) = ν.restrict physicalCell ∧
  ∀ p ∈ coordinateCell, coordinateWeight p = physicalWeight (T p)

theorem HasENNRealCellPullback.hCOV
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Measure X) (ν : Measure Y) (T : X → Y)
    (coordinateCell : Set X) (physicalCell : Set Y)
    (physicalWeight : Y → ℝ≥0∞) (coordinateWeight : X → ℝ≥0∞)
    (hcoordinateCell : MeasurableSet coordinateCell)
    (h : HasENNRealCellPullback κ ν T coordinateCell physicalCell
      physicalWeight coordinateWeight) :
    ∫⁻ y in physicalCell, physicalWeight y ∂ν =
      ∫⁻ p in coordinateCell, coordinateWeight p ∂κ := by
  exact setLIntegral_eq_setLIntegral_of_map_restrict_eq κ ν T coordinateCell physicalCell
    physicalWeight coordinateWeight hcoordinateCell h.1 h.2.1 h.2.2.1 h.2.2.2

end
end VPSP.G2_2ENNRealPullbackInterface20260921

#print axioms VPSP.G2_2ENNRealPullbackInterface20260921.setLIntegral_eq_setLIntegral_of_map_restrict_eq
