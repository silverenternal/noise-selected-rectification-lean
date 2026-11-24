import Research.NoiseSelectedRectification.N1AffineTripleTubeOwnedRestrictionBridge20260924
import Research.NoiseSelectedRectification.N1AffineDependentSigmaCommonTarget20260924

/-!
# Restriction-stable all-child live COV

The full all-child COV is stable under every measurable physical subset of
the live tube cell.  The exact target is the full live selected measure
restricted to the selected-map image of that subset.  This removes the
incorrect global requirement that a least-owned cell equal its original
overlapping positive-radius tube.
-/

namespace VPSP.N1AffineAllChildOwnedRestrictionCOV20260924

open Filter Set MeasureTheory
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineSigmaTaggedTargetSupport20260924
open VPSP.N1AffineDependentSigmaCommonTarget20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- The corrected all-child measure is concentrated on its literal physical
cell. -/
theorem correctedExplicitCellMeasure_ae_mem_cell {q : ℕ}
    (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∀ᵐ z ∂(P.correctedExplicitCellMeasure prior epsilon), z ∈ P.cell := by
  rw [P.correctedExplicitCellMeasure_eq_physical prior epsilon]
  exact
    (withDensity_absolutelyContinuous
      ((volume : Measure Plane).restrict P.cell)
      (P.physicalWeight prior epsilon)).ae_le
      (ae_restrict_mem P.cell_measurable)

/-- Restricting the corrected measure to a selected preimage is unchanged if
the physical cell is inserted explicitly. -/
theorem restrict_corrected_physicalSubset_eq_preimage
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (T : Set P.SelectedProductSpace) :
    (P.correctedExplicitCellMeasure prior epsilon).restrict
        (P.physicalSubset T) =
      (P.correctedExplicitCellMeasure prior epsilon).restrict
        (P.physicalToSelected ⁻¹' T) := by
  apply Measure.restrict_congr_set
  filter_upwards [correctedExplicitCellMeasure_ae_mem_cell P prior epsilon] with z hz
  apply propext
  simp only [AffineAlignedNormalTubeCOVData.physicalSubset]
  exact and_iff_right hz

/-- Full all-child measurable-subset COV restricts to every measurable
selected target, on the exact physical subcell over that target. -/
theorem map_restrict_corrected_physicalSubset
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV : HasAffineAllChildMeasurableSubsetCOV P prior epsilon)
    (T : Set P.SelectedProductSpace) (hT : MeasurableSet T) :
    Measure.map P.physicalToSelected
        ((P.correctedExplicitCellMeasure prior epsilon).restrict
          (P.physicalSubset T)) =
      (P.liveSelectedCellMeasure prior epsilon).restrict T := by
  have hmap :=
    (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq P prior epsilon).mp hCOV
  calc
    Measure.map P.physicalToSelected
        ((P.correctedExplicitCellMeasure prior epsilon).restrict
          (P.physicalSubset T)) =
      Measure.map P.physicalToSelected
        ((P.correctedExplicitCellMeasure prior epsilon).restrict
          (P.physicalToSelected ⁻¹' T)) := by
            rw [restrict_corrected_physicalSubset_eq_preimage P prior epsilon T]
    _ = (Measure.map P.physicalToSelected
          (P.correctedExplicitCellMeasure prior epsilon)).restrict T :=
      (Measure.restrict_map P.measurable_physicalToSelected hT).symm
    _ = (P.liveSelectedCellMeasure prior epsilon).restrict T := by
      rw [hmap]

/-- The selected coordinate is injective on the retained physical cell,
because the common-window certificate places that cell inside the source of
the same literal local homeomorphism. -/
theorem injOn_physicalToSelected_cell
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q) :
    Set.InjOn P.physicalToSelected P.cell := by
  intro x hx y hy hxy
  apply (rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)).injOn
  · rw [← euclideanRankSelectedProductChart_source]
    exact P.window.criterion.square_subset_selectedSource hx
  · rw [← euclideanRankSelectedProductChart_source]
    exact P.window.criterion.square_subset_selectedSource hy
  · change rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0 : Plane) x =
        rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane) y at hxy
    exact hxy

/-- Every measurable physical subset of the cell has a measurable selected
image. -/
theorem measurableSet_image_physicalToSelected
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    (S : Set Plane) (hS : MeasurableSet S) (hsubset : S ⊆ P.cell) :
    MeasurableSet (P.physicalToSelected '' S) := by
  exact hS.image_of_measurable_injOn P.measurable_physicalToSelected
    ((injOn_physicalToSelected_cell P).mono hsubset)

/-- Literal recovery of a physical subset from its selected image, relative
to the physical cell supporting the corrected measure. -/
theorem physicalSubset_image_eq
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    (S : Set Plane) (hsubset : S ⊆ P.cell) :
    P.physicalSubset (P.physicalToSelected '' S) = S := by
  ext x
  constructor
  · rintro ⟨hxcell, y, hyS, hyx⟩
    have hycell := hsubset hyS
    have : y = x := injOn_physicalToSelected_cell P hycell hxcell hyx
    simpa [this] using hyS
  · intro hxS
    exact ⟨hsubset hxS, mem_image_of_mem P.physicalToSelected hxS⟩

/-- Restriction-stable all-child COV on an arbitrary measurable owned
subset.  Both source and target are literal restrictions; no full-cell
equality is used. -/
theorem map_restrict_corrected_measurable_subset
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV : HasAffineAllChildMeasurableSubsetCOV P prior epsilon)
    (S : Set Plane) (hS : MeasurableSet S) (hsubset : S ⊆ P.cell) :
    Measure.map P.physicalToSelected
        ((P.correctedExplicitCellMeasure prior epsilon).restrict S) =
      (P.liveSelectedCellMeasure prior epsilon).restrict
        (P.physicalToSelected '' S) := by
  have himage := measurableSet_image_physicalToSelected P S hS hsubset
  simpa only [physicalSubset_image_eq P S hsubset] using
    map_restrict_corrected_physicalSubset P prior epsilon hCOV
      (P.physicalToSelected '' S) himage

/-! ### Direct active-triple handoff -/

theorem activeAffineCoreTube_map_ownedCorrectedRestriction
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hCOV : HasAffineAllChildMeasurableSubsetCOV
      (activeAffineCoreTubeCOVData p hp n) prior epsilon) :
    let Q := activeAffineCoreTubeCOVData p hp n
    let owned := affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) (encodeAffineCoreTubeTriple (p, n))
    Measure.map Q.physicalToSelected
        ((Q.correctedExplicitCellMeasure prior epsilon).restrict owned) =
      (Q.liveSelectedCellMeasure prior epsilon).restrict
        (Q.physicalToSelected '' owned) := by
  dsimp only
  exact map_restrict_corrected_measurable_subset
    (activeAffineCoreTubeCOVData p hp n) prior epsilon hCOV _
    (measurableSet_affineCoreTubeOwnedCell _) 
    (affineCoreTubeOwnedCell_subset_activeCOVData_cell p hp n)

/-! ### Countable dependent-Sigma consumer for owned restrictions -/

abbrev AffineAllChildOwnedCommonTarget {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) :=
  Σ i, (P i).SelectedProductSpace

def affineAllChildOwnedCommonEmbedding {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    (P i).SelectedProductSpace → AffineAllChildOwnedCommonTarget P :=
  @Sigma.mk PairIndex (fun j => (P j).SelectedProductSpace) i

theorem measurable_affineAllChildOwnedCommonEmbedding {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    Measurable (affineAllChildOwnedCommonEmbedding P i) :=
  measurable_sigmaMk i

def affineAllChildOwnedCommonLocalMap {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    Plane → AffineAllChildOwnedCommonTarget P :=
  affineAllChildOwnedCommonEmbedding P i ∘ (P i).physicalToSelected

theorem measurable_affineAllChildOwnedCommonLocalMap {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    Measurable (affineAllChildOwnedCommonLocalMap P i) :=
  (measurable_affineAllChildOwnedCommonEmbedding P i).comp
    (P i).measurable_physicalToSelected

/-- Exact tagged target component corresponding to an owned physical cell. -/
def affineAllChildOwnedCommonLiveMeasure {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (cell : PairIndex → Set Plane) (i : PairIndex) :
    Measure (AffineAllChildOwnedCommonTarget P) :=
  Measure.map (affineAllChildOwnedCommonEmbedding P i)
    (((P i).liveSelectedCellMeasure prior epsilon).restrict
      ((P i).physicalToSelected '' cell i))

theorem map_affineAllChildOwnedCommonLocalMap {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (cell : PairIndex → Set Plane)
    (hcellMeasurable : ∀ i, MeasurableSet (cell i))
    (hcellSubset : ∀ i, cell i ⊆ (P i).cell)
    (hCOV : ∀ i, HasAffineAllChildMeasurableSubsetCOV (P i) prior epsilon)
    (i : PairIndex) :
    Measure.map (affineAllChildOwnedCommonLocalMap P i)
        (((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i)) =
      affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i := by
  rw [affineAllChildOwnedCommonLocalMap,
    affineAllChildOwnedCommonLiveMeasure,
    ← Measure.map_map (measurable_affineAllChildOwnedCommonEmbedding P i)
      (P i).measurable_physicalToSelected,
    map_restrict_corrected_measurable_subset (P i) prior epsilon (hCOV i)
      (cell i) (hcellMeasurable i) (hcellSubset i)]

def affineAllChildOwnedCommonTargetSupport {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    Set (AffineAllChildOwnedCommonTarget P) :=
  sigmaTargetFibre (fun j => (P j).SelectedProductSpace) i

theorem measurableSet_affineAllChildOwnedCommonTargetSupport {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) (i : PairIndex) :
    MeasurableSet (affineAllChildOwnedCommonTargetSupport P i) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  change MeasurableSet
    ((@Sigma.mk PairIndex (fun k => (P k).SelectedProductSpace) j) ⁻¹'
      affineAllChildOwnedCommonTargetSupport P i)
  by_cases hji : j = i
  · subst j
    convert (MeasurableSet.univ : MeasurableSet
      (Set.univ : Set ((P i).SelectedProductSpace))) using 1
    ext y
    simp [affineAllChildOwnedCommonTargetSupport, sigmaTargetFibre]
  · convert (MeasurableSet.empty : MeasurableSet
      (∅ : Set ((P j).SelectedProductSpace))) using 1
    ext y
    simp [affineAllChildOwnedCommonTargetSupport, sigmaTargetFibre, hji]

theorem pairwiseDisjoint_affineAllChildOwnedCommonTargetSupport {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q) :
    Pairwise (Function.onFun Disjoint
      (affineAllChildOwnedCommonTargetSupport P)) :=
  pairwiseDisjoint_sigmaTargetFibre (fun j => (P j).SelectedProductSpace)

theorem affineAllChildOwnedCommonLiveMeasure_compl_support {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (cell : PairIndex → Set Plane) (i : PairIndex) :
    affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i
        (affineAllChildOwnedCommonTargetSupport P i)ᶜ = 0 := by
  simpa [affineAllChildOwnedCommonLiveMeasure,
      affineAllChildOwnedCommonEmbedding,
      affineAllChildOwnedCommonTargetSupport, sigmaTaggedTargetMeasure] using
    (sigmaTaggedTargetMeasure_compl_fibre
      (Y := fun j => (P j).SelectedProductSpace)
      (fun j => ((P j).liveSelectedCellMeasure prior epsilon).restrict
        ((P j).physicalToSelected '' cell j))
      (fun j => measurable_affineAllChildOwnedCommonEmbedding P j)
      (fun j => measurableSet_affineAllChildOwnedCommonTargetSupport P j) i)

/-- Global countable owned-restriction caller.  Its components are the exact
corrected restrictions and the exact selected-image live restrictions.  It
therefore needs neither `owned = full tube` nor `restricted = full corrected
measure`. -/
theorem affineAllChild_ownedRestriction_piecewise_COV_package {q : ℕ}
    (P : PairIndex → AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (cell : PairIndex → Set Plane)
    (hcellMeasurable : ∀ i, MeasurableSet (cell i))
    (hcellDisjoint : Pairwise (Function.onFun Disjoint cell))
    (hcellSubset : ∀ i, cell i ⊆ (P i).cell)
    (hCOV : ∀ i, HasAffineAllChildMeasurableSubsetCOV (P i) prior epsilon)
    (fallback : Plane → AffineAllChildOwnedCommonTarget P)
    (hfallback : Measurable fallback)
    (hpos : ∃ i, 0 <
      ((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i) Set.univ)
    (hfinite : (∑' i,
      ((P i).correctedExplicitCellMeasure prior epsilon).restrict
        (cell i) Set.univ) ≠ ∞) :
    (Pairwise fun i j => Measure.MutuallySingular
      (((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i))
      (((P j).correctedExplicitCellMeasure prior epsilon).restrict (cell j))) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i)
      (affineAllChildOwnedCommonLiveMeasure P prior epsilon cell j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i =>
        ((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i))) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAllChildOwnedCommonLiveMeasure
        P prior epsilon cell))) ∧
    Measure.map
        (countablePiecewiseMap cell
          (affineAllChildOwnedCommonLocalMap P) fallback)
        (affineNormalizeMeasure
          (Measure.sum fun i =>
            ((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i))) =
      affineNormalizeMeasure
        (Measure.sum (affineAllChildOwnedCommonLiveMeasure
          P prior epsilon cell)) := by
  apply countable_piecewise_normalized_probability_COV_package
    cell (affineAllChildOwnedCommonLocalMap P) fallback
    (fun i => ((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i))
    (affineAllChildOwnedCommonLiveMeasure P prior epsilon cell)
    (affineAllChildOwnedCommonTargetSupport P)
  · exact hcellMeasurable
  · exact hcellDisjoint
  · exact measurable_affineAllChildOwnedCommonLocalMap P
  · exact hfallback
  · exact map_affineAllChildOwnedCommonLocalMap P prior epsilon cell
      hcellMeasurable hcellSubset hCOV
  · intro i
    rw [Measure.restrict_apply (hcellMeasurable i).compl]
    simp
  · exact affineAllChildOwnedCommonLiveMeasure_compl_support
      P prior epsilon cell
  · exact pairwiseDisjoint_affineAllChildOwnedCommonTargetSupport P
  · exact hpos
  · exact hfinite

end
end VPSP.N1AffineAllChildOwnedRestrictionCOV20260924

#print axioms VPSP.N1AffineAllChildOwnedRestrictionCOV20260924.map_restrict_corrected_measurable_subset
#print axioms VPSP.N1AffineAllChildOwnedRestrictionCOV20260924.activeAffineCoreTube_map_ownedCorrectedRestriction
#print axioms VPSP.N1AffineAllChildOwnedRestrictionCOV20260924.map_affineAllChildOwnedCommonLocalMap
#print axioms VPSP.N1AffineAllChildOwnedRestrictionCOV20260924.affineAllChild_ownedRestriction_piecewise_COV_package
