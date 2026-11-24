import Research.NoiseSelectedRectification.N1AffineCountablePiecewiseMapCOVAssembly20260924
import Research.NoiseSelectedRectification.N1AffinePhysicalToSelectedProductMeasurability20260924
import Research.NoiseSelectedRectification.N1AffineSigmaTaggedTargetSupport20260924

/-!
# A common measurable target for dependent affine selected products

The selected product attached to an aligned cell depends on its anchored
centre.  Consequently a countable family of such products is not a family of
maps into one definitionally fixed type.  The literal common target is their
dependent sum.  No identification between distinct normal or tangent
subspaces is made.

This file transports each local map and live measure through the canonical
Sigma injection.  The tag fibres are measurable and pairwise disjoint, so the
transported data has exactly the shape required by the countable piecewise-map
COV assembly.
-/

namespace VPSP.N1AffineDependentSigmaCommonTarget20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineSigmaTaggedTargetSupport20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Each canonical injection into Mathlib's dependent-sum measurable space is
measurable by the defining infimum of the fibrewise final structures. -/
theorem measurable_sigmaMk
    {I : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)] (i : I) :
    Measurable (@Sigma.mk I Y i : Y i → Σ j, Y j) := by
  apply Measurable.of_le_map
  exact iInf_le _ i

variable {I : Type*} [Countable I]
variable {q : ℕ}
variable {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  affineSheetNSRSSkeleton_hasLocalStratumOwnership}

/-- Literal common codomain for a family of centre-dependent selected
products. -/
abbrev AffineAlignedCommonSelectedTarget
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) :=
  Σ i, AffineAlignedSelectedProductSpace (P i)

/-- The literal injection of the `i`-th selected product into the common
dependent target. -/
def affineAlignedCommonTargetEmbedding
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    AffineAlignedSelectedProductSpace (P i) →
      AffineAlignedCommonSelectedTarget P :=
  @Sigma.mk I (fun j ↦ AffineAlignedSelectedProductSpace (P j)) i

theorem measurable_affineAlignedCommonTargetEmbedding
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    Measurable (affineAlignedCommonTargetEmbedding P i) :=
  measurable_sigmaMk
    (Y := fun j ↦ AffineAlignedSelectedProductSpace (P j)) i

/-- The `i`-th literal physical coordinate followed by its Sigma injection. -/
def affineAlignedCommonLocalMap
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    Plane → AffineAlignedCommonSelectedTarget P :=
  affineAlignedCommonTargetEmbedding P i ∘
    affineAlignedPhysicalToSelectedProduct (P i)

theorem measurable_affineAlignedCommonLocalMap
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    Measurable (affineAlignedCommonLocalMap P i) :=
  (measurable_affineAlignedCommonTargetEmbedding P i).comp
    (measurable_affineAlignedPhysicalToSelectedProduct (P i))

/-- The live selected measure transported into the common dependent target. -/
def affineAlignedCommonLiveMeasure
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (i : I) : Measure (AffineAlignedCommonSelectedTarget P) :=
  Measure.map (affineAlignedCommonTargetEmbedding P i)
    (affineLiveSelectedCellMeasure (P i) prior epsilon)

/-- The measurable tag fibre supporting the transported `i`-th measure. -/
def affineAlignedCommonTargetSupport
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    Set (AffineAlignedCommonSelectedTarget P) :=
  sigmaTargetFibre (fun j ↦ AffineAlignedSelectedProductSpace (P j)) i

theorem measurableSet_affineAlignedCommonTargetSupport
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) (i : I) :
    MeasurableSet (affineAlignedCommonTargetSupport P i) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  change MeasurableSet
    ((@Sigma.mk I (fun k ↦ AffineAlignedSelectedProductSpace (P k)) j) ⁻¹'
      affineAlignedCommonTargetSupport P i)
  by_cases hji : j = i
  · subst j
    convert (MeasurableSet.univ : MeasurableSet
      (Set.univ : Set (AffineAlignedSelectedProductSpace (P i)))) using 1
    ext y
    simp [affineAlignedCommonTargetSupport, sigmaTargetFibre]
  · convert (MeasurableSet.empty : MeasurableSet
      (∅ : Set (AffineAlignedSelectedProductSpace (P j)))) using 1
    ext y
    simp [affineAlignedCommonTargetSupport, sigmaTargetFibre, hji]

theorem pairwiseDisjoint_affineAlignedCommonTargetSupport
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape) :
    Pairwise (Function.onFun Disjoint (affineAlignedCommonTargetSupport P)) :=
  pairwiseDisjoint_sigmaTargetFibre
    (fun j ↦ AffineAlignedSelectedProductSpace (P j))

theorem affineAlignedCommonLiveMeasure_compl_support
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (i : I) :
    affineAlignedCommonLiveMeasure P prior epsilon i
        (affineAlignedCommonTargetSupport P i)ᶜ = 0 := by
  simpa [affineAlignedCommonLiveMeasure, affineAlignedCommonTargetEmbedding,
      affineAlignedCommonTargetSupport, sigmaTaggedTargetMeasure] using
    (sigmaTaggedTargetMeasure_compl_fibre
      (Y := fun j ↦ AffineAlignedSelectedProductSpace (P j))
      (fun j ↦ affineLiveSelectedCellMeasure (P j) prior epsilon)
      (fun j ↦ measurable_affineAlignedCommonTargetEmbedding P j)
      (fun j ↦ measurableSet_affineAlignedCommonTargetSupport P j) i)

/-- A local exact COV remains exact after both sides are transported into the
common dependent target. -/
theorem map_affineAlignedCommonLocalMap_eq_commonLiveMeasure
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (i : I)
    (hCOV : Measure.map (affineAlignedPhysicalToSelectedProduct (P i))
        (affineCorrectedExplicitCellMeasure (P i) prior epsilon) =
      affineLiveSelectedCellMeasure (P i) prior epsilon) :
    Measure.map (affineAlignedCommonLocalMap P i)
        (affineCorrectedExplicitCellMeasure (P i) prior epsilon) =
      affineAlignedCommonLiveMeasure P prior epsilon i := by
  rw [affineAlignedCommonLocalMap, affineAlignedCommonLiveMeasure,
    ← Measure.map_map (measurable_affineAlignedCommonTargetEmbedding P i)
      (measurable_affineAlignedPhysicalToSelectedProduct (P i)), hCOV]

/-- Concrete type-correct caller for the registered piecewise-map assembly.
All varying selected products have already been embedded into one measurable
Sigma target; only the ordinary source support, disjointness, positivity and
finiteness facts remain premises of the global application. -/
theorem affineAligned_dependentSigma_piecewise_COV_package
    (P : I → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (fallback : Plane → AffineAlignedCommonSelectedTarget P)
    (hfallback : Measurable fallback)
    (hCOV : ∀ i, Measure.map (affineAlignedPhysicalToSelectedProduct (P i))
        (affineCorrectedExplicitCellMeasure (P i) prior epsilon) =
      affineLiveSelectedCellMeasure (P i) prior epsilon)
    (hsourceSupport : ∀ i,
      affineCorrectedExplicitCellMeasure (P i) prior epsilon ((P i).cell)ᶜ = 0)
    (hsourceDisjoint : Pairwise (Function.onFun Disjoint (fun i ↦ (P i).cell)))
    (hpos : ∃ i, 0 < affineCorrectedExplicitCellMeasure (P i) prior epsilon Set.univ)
    (hfinite : (∑' i, affineCorrectedExplicitCellMeasure
      (P i) prior epsilon Set.univ) ≠ ∞) :
    (Pairwise fun i j => Measure.MutuallySingular
        (affineCorrectedExplicitCellMeasure (P i) prior epsilon)
        (affineCorrectedExplicitCellMeasure (P j) prior epsilon)) ∧
    (Pairwise fun i j => Measure.MutuallySingular
        (affineAlignedCommonLiveMeasure P prior epsilon i)
        (affineAlignedCommonLiveMeasure P prior epsilon j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i ↦ affineCorrectedExplicitCellMeasure (P i) prior epsilon)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon))) ∧
    Measure.map
        (countablePiecewiseMap (fun i ↦ (P i).cell)
          (affineAlignedCommonLocalMap P) fallback)
        (affineNormalizeMeasure
          (Measure.sum fun i ↦ affineCorrectedExplicitCellMeasure (P i) prior epsilon)) =
      affineNormalizeMeasure
        (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon)) := by
  apply countable_piecewise_normalized_probability_COV_package
    (fun i ↦ (P i).cell) (affineAlignedCommonLocalMap P) fallback
    (fun i ↦ affineCorrectedExplicitCellMeasure (P i) prior epsilon)
    (affineAlignedCommonLiveMeasure P prior epsilon)
    (affineAlignedCommonTargetSupport P)
  · exact fun i ↦ (P i).cell_measurable
  · exact hsourceDisjoint
  · exact measurable_affineAlignedCommonLocalMap P
  · exact hfallback
  · exact fun i ↦ map_affineAlignedCommonLocalMap_eq_commonLiveMeasure
      P prior epsilon i (hCOV i)
  · exact hsourceSupport
  · exact affineAlignedCommonLiveMeasure_compl_support P prior epsilon
  · exact pairwiseDisjoint_affineAlignedCommonTargetSupport P
  · exact hpos
  · exact hfinite

end
end VPSP.N1AffineDependentSigmaCommonTarget20260924

#print axioms VPSP.N1AffineDependentSigmaCommonTarget20260924.measurable_sigmaMk
#print axioms VPSP.N1AffineDependentSigmaCommonTarget20260924.map_affineAlignedCommonLocalMap_eq_commonLiveMeasure
#print axioms VPSP.N1AffineDependentSigmaCommonTarget20260924.affineAligned_dependentSigma_piecewise_COV_package
