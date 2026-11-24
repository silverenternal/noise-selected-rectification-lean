import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.N1AffineClosedGridGqBudget20260924
import Research.NoiseSelectedRectification.N1AffineIntrinsicMeasureFinitenessFromBudget20260924
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# Explicit global physical consumer for the affine sheet

The generic canonical physical region is built from the sources selected by
the strict inverse-function-theorem construction.  A global affine chart
cannot be substituted for those selected sources definitionally.  This file
therefore gives the affine calibration its own typed physical consumer.

The consumer uses the already registered global affine product coordinate
and its measure-preserving inverse.  Its one ambient cell is the source of
the global explicit COV consumer, hence all of the ambient plane.  Its one
zero-slice charge is the literal existing `intrinsicMeasure` of the literal
affine zero fibre.  Thus the registered affine closed-grid budget proves
finiteness of exactly that charge, while the physical complement is empty.

No theorem below identifies this allocation with
`nearLevelCanonicalAllocatedCell`, its charge with canonical `sliceCharge`,
or the global product coordinate with the selected strict-IFT chart.  The
module is an affine-only alternative consumer, not a proof of canonical
nonescape for the generic construction.
-/

namespace VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2ExplicitChartCOVConsumer20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The physical region owned by the explicit affine global chart.  It is
named through the actual registered explicit-COV consumer rather than by an
unrelated set parameter. -/
def affineExplicitPhysicalRegion : Set Plane :=
  affineSheetIdentityExplicitConsumer.source

theorem affineExplicitPhysicalRegion_eq_univ :
    affineExplicitPhysicalRegion = (Set.univ : Set Plane) := by
  rfl

theorem measurableSet_affineExplicitPhysicalRegion :
    MeasurableSet affineExplicitPhysicalRegion := by
  exact affineSheetIdentityExplicitConsumer.source_measurable

/-- The first displayed global coordinate is the scalar value of the literal
affine residual.  This is the normal-coordinate semantic guard missing from
a bare globally invertible ambient map. -/
theorem affineSheetGlobalProductCoordinate_fst_eq_residualScalar (z : Plane) :
    (affineSheetGlobalProductCoordinate z).1 =
      lineToScalar (affineSheetNSRSSkeleton.residual z) := by
  have hres : affineSheetNSRSSkeleton.residual z =
      scalarToLine (planeToPair z).2 := by
    change scalarToLine (affineSheetForward (planeToPair z)) - scalarToLine 0 =
      scalarToLine (planeToPair z).2
    apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
    ext i
    fin_cases i
    simp [scalarToLine, affineSheetForward]
  rw [hres, lineToScalar_scalarToLine]
  rfl

/-- Explicit affine nonescape has the same logical shape as the generic
near-level condition, but names the explicit physical region. -/
def HasAffineExplicitNearLevelNonescape : Prop :=
  ∃ level : ℝ, 0 < level ∧ ∀ z : Plane,
    ‖affineSheetNSRSSkeleton.residual z‖ < level →
      z ∈ affineExplicitPhysicalRegion

/-- Every positive level is a valid nonescape level because the global
affine chart owns the entire ambient plane. -/
theorem affineSheet_hasAffineExplicitNearLevelNonescape
    (level : ℝ) (hlevel : 0 < level) :
    HasAffineExplicitNearLevelNonescape := by
  refine ⟨level, hlevel, ?_⟩
  intro z hz
  rw [affineExplicitPhysicalRegion_eq_univ]
  exact Set.mem_univ z

/-- A countable one-cell presentation of the same physical region.  The
countable type matches downstream summation APIs without inventing further
geometric pieces. -/
def affineExplicitAllocatedCell (n : ℕ) : Set Plane :=
  if n = 0 then affineExplicitPhysicalRegion else ∅

theorem measurableSet_affineExplicitAllocatedCell (n : ℕ) :
    MeasurableSet (affineExplicitAllocatedCell n) := by
  by_cases hn : n = 0
  · simp [affineExplicitAllocatedCell, hn,
      measurableSet_affineExplicitPhysicalRegion]
  · simp [affineExplicitAllocatedCell, hn]

theorem pairwiseDisjoint_affineExplicitAllocatedCell :
    Pairwise (Function.onFun Disjoint affineExplicitAllocatedCell) := by
  intro i j hij
  unfold Function.onFun
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := by
      intro hj0
      exact hij hj0.symm
    rw [affineExplicitAllocatedCell, if_pos rfl,
      affineExplicitAllocatedCell, if_neg hj]
    exact Set.disjoint_empty _
  · rw [affineExplicitAllocatedCell, if_neg hi]
    exact (Set.disjoint_empty _).symm

def affineExplicitAllocatedRegion : Set Plane :=
  ⋃ n, affineExplicitAllocatedCell n

theorem affineExplicitAllocatedRegion_eq_univ :
    affineExplicitAllocatedRegion = (Set.univ : Set Plane) := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro z hz
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  simp [affineExplicitAllocatedCell, affineExplicitPhysicalRegion_eq_univ]

theorem measurableSet_affineExplicitAllocatedRegion :
    MeasurableSet affineExplicitAllocatedRegion := by
  exact MeasurableSet.iUnion measurableSet_affineExplicitAllocatedCell

/-- The exact typed producer exported to affine consumers.  Its coordinate,
inverse, ambient measure, region, and cells are all named literally. -/
structure AffineExplicitGlobalPhysicalProducer where
  physicalRegion : Set Plane
  allocatedCell : ℕ → Set Plane
  region_eq_registeredSource :
    physicalRegion = affineSheetIdentityExplicitConsumer.source
  coordinate_leftInverse : Function.LeftInverse
    affineSheetGlobalProductCoordinateInv affineSheetGlobalProductCoordinate
  coordinate_rightInverse : Function.RightInverse
    affineSheetGlobalProductCoordinateInv affineSheetGlobalProductCoordinate
  normalCoordinate_eq_residualScalar : ∀ z,
    (affineSheetGlobalProductCoordinate z).1 =
      lineToScalar (affineSheetNSRSSkeleton.residual z)
  coordinateInv_measurePreserving : MeasurePreserving
    affineSheetGlobalProductCoordinateInv (volume : Measure (ℝ × ℝ))
      (volume : Measure Plane)
  cells_measurable : ∀ n, MeasurableSet (allocatedCell n)
  cells_pairwise : Pairwise (Function.onFun Disjoint allocatedCell)
  cells_cover_region : (⋃ n, allocatedCell n) = physicalRegion

/-- The registered global affine coordinate and one-cell allocation satisfy
the explicit producer interface without invoking the strict-IFT source. -/
def affineExplicitGlobalPhysicalProducer :
    AffineExplicitGlobalPhysicalProducer where
  physicalRegion := affineExplicitPhysicalRegion
  allocatedCell := affineExplicitAllocatedCell
  region_eq_registeredSource := rfl
  coordinate_leftInverse := affineSheetGlobalProductCoordinate_left_inv
  coordinate_rightInverse := affineSheetGlobalProductCoordinate_right_inv
  normalCoordinate_eq_residualScalar :=
    affineSheetGlobalProductCoordinate_fst_eq_residualScalar
  coordinateInv_measurePreserving :=
    measurePreserving_affineSheetGlobalProductCoordinateInv
  cells_measurable := measurableSet_affineExplicitAllocatedCell
  cells_pairwise := pairwiseDisjoint_affineExplicitAllocatedCell
  cells_cover_region := by
    change affineExplicitAllocatedRegion = affineExplicitPhysicalRegion
    rw [affineExplicitAllocatedRegion_eq_univ,
      affineExplicitPhysicalRegion_eq_univ]

/-- The corresponding zero-slice cells use the literal affine zero fibre,
with no replacement by a coordinate-axis set. -/
def affineExplicitZeroSliceCell (n : ℕ) : Set Plane :=
  affineExplicitAllocatedCell n ∩ affineSheetNSRSSkeleton.zeroFibre

theorem affineExplicitZeroSliceCell_zero :
    affineExplicitZeroSliceCell 0 = affineSheetNSRSSkeleton.zeroFibre := by
  simp [affineExplicitZeroSliceCell, affineExplicitAllocatedCell,
    affineExplicitPhysicalRegion_eq_univ]

theorem affineExplicitZeroSliceCell_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    affineExplicitZeroSliceCell n = ∅ := by
  simp [affineExplicitZeroSliceCell, affineExplicitAllocatedCell, hn]

/-- The affine explicit charge uses the same closed-grid intrinsic measure as
the canonical charge module, evaluated on the explicit allocation's literal
zero-slice cell. -/
def affineExplicitSliceCharge (q n : ℕ) : ℝ≥0∞ :=
  intrinsicMeasure q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
    (affineExplicitZeroSliceCell n)

theorem affineExplicitSliceCharge_zero (q : ℕ) :
    affineExplicitSliceCharge q 0 =
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  rw [affineExplicitSliceCharge, affineExplicitZeroSliceCell_zero]

theorem affineExplicitSliceCharge_of_ne_zero (q : ℕ) {n : ℕ} (hn : n ≠ 0) :
    affineExplicitSliceCharge q n = 0 := by
  rw [affineExplicitSliceCharge, affineExplicitZeroSliceCell_of_ne_zero hn]
  exact measure_empty

/-- The full countable explicit charge is exactly the intrinsic mass of the
literal affine zero fibre. -/
theorem tsum_affineExplicitSliceCharge (q : ℕ) :
    (∑' n, affineExplicitSliceCharge q n) =
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  rw [tsum_eq_single 0]
  · exact affineExplicitSliceCharge_zero q
  · intro n hn
    exact affineExplicitSliceCharge_of_ne_zero q hn

/-- The already registered affine `G_q` budget closes the explicit global
physical charge without a canonical nonescape premise. -/
theorem tsum_affineExplicitSliceCharge_lt_top (q : ℕ) :
    (∑' n, affineExplicitSliceCharge q n) < ∞ := by
  rw [tsum_affineExplicitSliceCharge]
  exact intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget q
    (affineSheet_hasClosedGridIntrinsicGqBudget q)

/-- NNReal charges are summable as a direct consequence of the same literal
ENNReal total-charge bound. -/
theorem summable_affineExplicitSliceCharge_toNNReal (q : ℕ) :
    Summable (fun n => (affineExplicitSliceCharge q n).toNNReal) := by
  apply ENNReal.summable_toNNReal_of_tsum_ne_top
  exact ne_of_lt (tsum_affineExplicitSliceCharge_lt_top q)

/-- Exact evidence-style reassembly on the same explicit physical cells.
This is the affine global counterpart of the set-theoretic part of the
canonical promoted-allocation consumer. -/
theorem integral_eq_tsum_affineExplicitAllocatedCell
    (mu : Measure Plane) (f : Plane → ℝ) :
    (∫ x, f x ∂mu) =
      ∑' n, ∫ x in affineExplicitAllocatedCell n, f x ∂mu := by
  rw [tsum_eq_single 0]
  · simp [affineExplicitAllocatedCell, affineExplicitPhysicalRegion_eq_univ]
  · intro n hn
    simp [affineExplicitAllocatedCell, hn]

/-- In particular the true residual-Gaussian evidence is exactly the sum over
the explicit allocation, with no separately chosen numerator cells. -/
theorem residualEvidence_eq_tsum_affineExplicitAllocatedCell
    (mu : Measure Plane) (epsilon : ℝ) :
    (∫ x, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu) =
      ∑' n, ∫ x in affineExplicitAllocatedCell n,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu := by
  exact integral_eq_tsum_affineExplicitAllocatedCell mu _

/-- The explicit allocation has no physical complement.  This is a literal
set statement, not an exponential estimate transferred from the canonical
consumer. -/
theorem affineExplicitAllocatedRegion_compl_eq_empty :
    affineExplicitAllocatedRegionᶜ = (∅ : Set Plane) := by
  rw [affineExplicitAllocatedRegion_eq_univ]
  exact compl_univ

/-- Consequently its genuine residual-Gaussian complement integral is zero
for every measure and every noise value. -/
theorem setIntegral_residualGaussianLikelihood_affineExplicitComplement_eq_zero
    (mu : Measure Plane) (epsilon : ℝ) :
    (∫ x in affineExplicitAllocatedRegionᶜ,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu) = 0 := by
  rw [affineExplicitAllocatedRegion_compl_eq_empty]
  exact setIntegral_empty

/-- The same empty-complement certificate applies to every scalar observable
without changing the physical region. -/
theorem setIntegral_test_mul_residualGaussianLikelihood_affineExplicitComplement_eq_zero
    (mu : Measure Plane) (test : Plane → ℝ) (epsilon : ℝ) :
    (∫ x in affineExplicitAllocatedRegionᶜ,
      test x * residualGaussianLikelihood affineSheetNSRSSkeleton epsilon x ∂mu) = 0 := by
  rw [affineExplicitAllocatedRegion_compl_eq_empty]
  exact setIntegral_empty

end
end VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924

#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.affineSheet_hasAffineExplicitNearLevelNonescape
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.affineSheetGlobalProductCoordinate_fst_eq_residualScalar
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.affineExplicitAllocatedRegion_eq_univ
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.tsum_affineExplicitSliceCharge
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.tsum_affineExplicitSliceCharge_lt_top
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.summable_affineExplicitSliceCharge_toNNReal
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.residualEvidence_eq_tsum_affineExplicitAllocatedCell
#print axioms VPSP.G2_2AffineExplicitGlobalPhysicalConsumer20260924.setIntegral_residualGaussianLikelihood_affineExplicitComplement_eq_zero
