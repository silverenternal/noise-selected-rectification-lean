import Research.NoiseSelectedRectification.N1AffineExplicitFibrewisePhysicalReassembly20260924
import Research.NoiseSelectedRectification.N1AffineUniformNormalConstant20260924

/-!
# Exact COV and uniform local mass for explicit fibrewise affine owners

The pair-owned physical cells are literal pullbacks through one explicit
global affine product chart.  Composing its inverse with translation preserves
volume, so the coupled coordinate density has an exact physical same-cell COV.
The uniform normal constant then gives a local same-cross-image mass bound at
every index.

The physical density is the translated pullback belonging to the same chart.
It is not replaced by the unshifted raw density or a live selected inverse-COV
density, and the cross-image is not enlarged to a canonical child charge.
-/

namespace VPSP.N1AffineExplicitFibrewiseLocalMass20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineChildBoundaryRefinedAnchoredAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAmbientRawNormalTubeCOV20260924
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineUniformNormalConstant20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The one physical weight paired with the fixed-centre explicit chart and
all of its pair-owned cells. -/
def affineExplicitFibrewisePhysicalWeight
    (q : affineSheetPlaneStratum ()) (z : Plane) : ℝ≥0∞ :=
  affineCoupledDensity (affineExplicitProductChart q z).1
    (affineExplicitProductChart q z).2

theorem measurable_affineExplicitFibrewisePhysicalWeight
    (q : affineSheetPlaneStratum ()) :
    Measurable (affineExplicitFibrewisePhysicalWeight q) := by
  rw [show affineExplicitFibrewisePhysicalWeight q =
    (fun p : ℝ × ℝ => affineCoupledDensity p.1 p.2) ∘
      affineExplicitProductChart q by rfl]
  exact measurable_affineCoupledDensity.comp
    (continuous_affineExplicitProductChart q).measurable

/-- Exact density bridge: centring the physical chart translates the existing
ambient raw density by the same centre. -/
theorem affineExplicitFibrewisePhysicalWeight_eq_translatedRaw
    (q : affineSheetPlaneStratum ()) (z : Plane) :
    affineExplicitFibrewisePhysicalWeight q z =
      affineExplicitRawDensity (z - (q : Plane)) := by
  rfl

/-- The displayed inverse is the global measure-preserving coordinate inverse
followed by a volume-preserving Euclidean translation. -/
theorem measurePreserving_affineExplicitProductChartInv
    (q : affineSheetPlaneStratum ()) :
    MeasurePreserving (affineExplicitProductChartInv q)
      (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) := by
  have htranslate : MeasurePreserving
      (fun z : Plane => z + (q : Plane)) volume volume := by
    simpa only [add_comm] using
      (measurePreserving_add_left volume (q : Plane))
  have hcomp := htranslate.comp
    measurePreserving_affineSheetGlobalProductCoordinateInv
  change MeasurePreserving
    (fun p : ℝ × ℝ => affineSheetGlobalProductCoordinateInv p + (q : Plane))
      (volume : Measure (ℝ × ℝ)) (volume : Measure Plane)
  simpa only [Function.comp_def] using hcomp

/-- Pulling one physical-cell indicator through the exact inverse gives the
indicator of the exact coordinate cell with the same coupled density. -/
theorem affineExplicitFibrewisePhysical_indicator_comp_inv
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) (n : ℕ) (p : ℝ × ℝ) :
    (affineExplicitFibrewisePhysicalCell q normalWindow base n).indicator
        (affineExplicitFibrewisePhysicalWeight q)
        (affineExplicitProductChartInv q p) =
      (fibrewiseDisjointifiedCoordinateCell normalWindow base n).indicator
        (fun u : ℝ × ℝ => affineCoupledDensity u.1 u.2) p := by
  by_cases hp : p ∈ fibrewiseDisjointifiedCoordinateCell normalWindow base n
  · have hphysical : affineExplicitProductChartInv q p ∈
        affineExplicitFibrewisePhysicalCell q normalWindow base n := by
      change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈
        fibrewiseDisjointifiedCoordinateCell normalWindow base n
      rwa [affineExplicitProductChart_rightInverse q p]
    rw [indicator_of_mem hphysical, indicator_of_mem hp]
    unfold affineExplicitFibrewisePhysicalWeight
    rw [affineExplicitProductChart_rightInverse q p]
  · have hphysical : affineExplicitProductChartInv q p ∉
        affineExplicitFibrewisePhysicalCell q normalWindow base n := by
      intro hmem
      apply hp
      change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈
        fibrewiseDisjointifiedCoordinateCell normalWindow base n at hmem
      rwa [affineExplicitProductChart_rightInverse q p] at hmem
    rw [indicator_of_notMem hphysical, indicator_of_notMem hp]

/-- Exact same-cell COV for every pair-owned physical cell.  Both sides use
the density paired with the same explicit chart and the same index. -/
theorem lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
    (q : affineSheetPlaneStratum ()) {normalWindow : Set ℝ}
    (hwindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q normalWindow base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p in fibrewiseDisjointifiedCoordinateCell normalWindow base n,
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) := by
  have hphysical := measurableSet_affineExplicitFibrewisePhysicalCell
    q hwindow base hbase n
  have hcoordinate := measurableSet_fibrewiseDisjointifiedCoordinateCell
    hwindow base hbase n
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    ((measurable_affineExplicitFibrewisePhysicalWeight q).indicator hphysical)
  calc
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q normalWindow base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
        ∫⁻ z, (affineExplicitFibrewisePhysicalCell q normalWindow base n).indicator
          (affineExplicitFibrewisePhysicalWeight q) z ∂volume :=
      (lintegral_indicator hphysical _).symm
    _ = ∫⁻ p,
        (affineExplicitFibrewisePhysicalCell q normalWindow base n).indicator
          (affineExplicitFibrewisePhysicalWeight q)
          (affineExplicitProductChartInv q p) ∂
            ((volume : Measure ℝ).prod volume) := by
      exact hcomp.symm
    _ = ∫⁻ p,
        (fibrewiseDisjointifiedCoordinateCell normalWindow base n).indicator
          (fun u : ℝ × ℝ => affineCoupledDensity u.1 u.2) p ∂
            ((volume : Measure ℝ).prod volume) := by
      apply lintegral_congr
      intro p
      exact affineExplicitFibrewisePhysical_indicator_comp_inv
        q normalWindow base n p
    _ = ∫⁻ p in fibrewiseDisjointifiedCoordinateCell normalWindow base n,
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) :=
      lintegral_indicator hcoordinate _

/-- The coordinate side can equivalently be written with the already
registered frozen global seed; this is the exact raw/frozen/coupled bridge. -/
theorem lintegral_affineExplicitFibrewisePhysicalWeight_eq_frozenSeed
    (q : affineSheetPlaneStratum ()) {normalWindow : Set ℝ}
    (hwindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q normalWindow base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p in fibrewiseDisjointifiedCoordinateCell normalWindow base n,
        frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
          (affineRawFrozenSeed affineGlobalProductWithLpEquiv) p ∂
            ((volume : Measure ℝ).prod volume) := by
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
    q hwindow base hbase n]
  apply lintegral_congr
  intro p
  exact (frozenGlobalSeed_eq_affineCoupledDensity p).symm

/-- Actual local bound on the literal pair-owned physical cell.  The same
physical weight and the same finite normal constant are used for every index. -/
theorem lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
    (q : affineSheetPlaneStratum ())
    (R : ℝ) (hR : 0 ≤ R)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (sameCrossImage : ℕ → Set Plane) (coefficient : ℕ → ℝ≥0∞)
    (hbaseArea : ∀ n,
      volume (disjointifyCover base n) ≤
        coefficient n * Measure.euclideanHausdorffMeasure 1 (sameCrossImage n))
    (n : ℕ) :
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q
        (affineUniformNormalWindow R) base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        (coefficient n *
          Measure.euclideanHausdorffMeasure 1 (sameCrossImage n)) := by
  calc
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q
        (affineUniformNormalWindow R) base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
        ∫⁻ p in fibrewiseDisjointifiedCoordinateCell
            (affineUniformNormalWindow R) base n,
          affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) :=
      lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
        q measurableSet_Icc base hbase n
    _ ≤ affineUniformNormalDeterminantConstant R *
        (coefficient n * Measure.euclideanHausdorffMeasure 1
          (sameCrossImage n)) :=
      lintegral_fibrewiseDisjointified_le_uniformConstant_mul_sameCrossImage
        R hR base hbase sameCrossImage coefficient hbaseArea n

/-- Specialization retaining the literal one-use affine cross-image at the
same pair-owned index. -/
theorem lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_affineCrossImage
    (q : affineSheetPlaneStratum ())
    (R : ℝ) (hR : 0 ≤ R)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (coefficient : ℕ → ℝ≥0∞)
    (hbaseArea : ∀ n,
      volume (disjointifyCover base n) ≤
        coefficient n * Measure.euclideanHausdorffMeasure 1
          (affineChildBoundaryImage A hnonescape hne n))
    (n : ℕ) :
    (∫⁻ z in affineExplicitFibrewisePhysicalCell q
        (affineUniformNormalWindow R) base n,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) ≤
      affineUniformNormalDeterminantConstant R *
        (coefficient n * Measure.euclideanHausdorffMeasure 1
          (affineChildBoundaryImage A hnonescape hne n)) := by
  exact lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_sameCrossImage
    q R hR base hbase (affineChildBoundaryImage A hnonescape hne)
      coefficient hbaseArea n

end
end VPSP.N1AffineExplicitFibrewiseLocalMass20260924

#print axioms VPSP.N1AffineExplicitFibrewiseLocalMass20260924.measurePreserving_affineExplicitProductChartInv
#print axioms VPSP.N1AffineExplicitFibrewiseLocalMass20260924.affineExplicitFibrewisePhysicalWeight_eq_translatedRaw
#print axioms VPSP.N1AffineExplicitFibrewiseLocalMass20260924.lintegral_affineExplicitFibrewisePhysicalWeight_eq_coordinate
#print axioms VPSP.N1AffineExplicitFibrewiseLocalMass20260924.lintegral_affineExplicitFibrewisePhysicalWeight_eq_frozenSeed
#print axioms VPSP.N1AffineExplicitFibrewiseLocalMass20260924.lintegral_affineExplicitFibrewisePhysicalCell_le_uniformConstant_mul_affineCrossImage
