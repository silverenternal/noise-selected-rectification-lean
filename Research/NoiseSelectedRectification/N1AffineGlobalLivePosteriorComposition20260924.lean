import Research.NoiseSelectedRectification.N1AffinePairSpecificRelativeInteriorCentres20260924
import Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
import Research.NoiseSelectedRectification.N1AffineDependentSigmaCommonTarget20260924

/-!
# Global affine live-posterior composition

This is the closest literal caller of the registered second-stage N1/G2
middleware.  A pair-specific candidate atlas is disjointified by the existing
cover-aware ownership operation.  The sole geometric coherence field says
that the resulting owners are the actual aligned cells used by the live COV.
The atlas itself carries the termwise measurable-subset COV payload.  From
these data the proof derives source disjointness, source support, exact
measure COV, the Gaussian finite-mass bound, the dependent-Sigma target
supports, the measurable piecewise map, and both probability normalizations.

Thus no premise repeats a conclusion already supplied by the registered
ownership, Gaussian-tail, Sigma-target, or piecewise-COV modules.  The two
genuinely unproduced inputs are bundled in `PairSpecificAffineLiveAtlas`:
realization of the owned atlas by literal aligned cells, and one positive
member of that same family.
-/

namespace VPSP.N1AffineGlobalLivePosteriorComposition20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineLiveSelectedTailMajorant20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineDependentSigmaCommonTarget20260924

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev PairIndex := ℕ × ℕ

variable {q : ℕ}
variable {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  affineSheetNSRSSkeleton_hasLocalStratumOwnership}

/-- The exact remaining producer boundary.  `atlas` supplies the
pair-specific relative-interior candidate cover and local live COV.  The
coherence field identifies its cover-aware owners with the literal cells in
`P`; positivity is required on one member of this identical family. -/
structure PairSpecificAffineLiveAtlas
    (target : Set Plane)
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) where
  allocation : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  atlas : PairSpecificAffineC1CandidateAtlas allocation hnonescape
    affineSheet_zeroFibre_nonempty target
    (fun p _ => HasAffineAlignedMeasurableSubsetCOV (P p) prior epsilon)
  owned_cell_eq : ∀ p, atlas.toOwnedCover.cell p = (P p).cell
  positiveIndex : PairIndex
  positive_mass :
    0 < affineCorrectedExplicitCellMeasure
      (P positiveIndex) prior epsilon Set.univ

/-- The corrected physical measure is supported on its literal aligned cell.
This fact is definitionally available from `restrict` and is therefore closed
here rather than retained as a global-caller premise. -/
theorem affineCorrectedExplicitCellMeasure_compl_cell
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    affineCorrectedExplicitCellMeasure P prior epsilon P.cellᶜ = 0 := by
  rw [affineCorrectedExplicitCellMeasure_eq_alignedPhysical]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply P.cell_measurable.compl]
  simp

/-- A canonical measurable fallback for the global piecewise map.  Its value
is irrelevant on the covered source, but fixing it here removes another
spurious premise from the final composition theorem. -/
def affineAlignedCommonFallback
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape) :
    Plane → AffineAlignedCommonSelectedTarget P :=
  fun _ => ⟨(0, 0), (0, 0)⟩

theorem measurable_affineAlignedCommonFallback
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape) :
    Measurable (affineAlignedCommonFallback P) :=
  measurable_const

/-- Actual global live posterior obtained by composing the registered
pair-specific atlas, cover-aware ownership, Gaussian tail, dependent-Sigma
target and piecewise COV assembly. -/
theorem pairSpecific_coverAware_global_live_posterior
    (target : Set Plane)
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (G : PairSpecificAffineLiveAtlas target P prior epsilon) :
    ((⋃ p, (P p).cell) = target) ∧
    (Pairwise fun i j => Measure.MutuallySingular
        (affineCorrectedExplicitCellMeasure (P i) prior epsilon)
        (affineCorrectedExplicitCellMeasure (P j) prior epsilon)) ∧
    (Pairwise fun i j => Measure.MutuallySingular
        (affineAlignedCommonLiveMeasure P prior epsilon i)
        (affineAlignedCommonLiveMeasure P prior epsilon j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i => affineCorrectedExplicitCellMeasure (P i) prior epsilon)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon))) ∧
    Measure.map
        (countablePiecewiseMap (fun i => (P i).cell)
          (affineAlignedCommonLocalMap P) (affineAlignedCommonFallback P))
        (affineNormalizeMeasure
          (Measure.sum fun i => affineCorrectedExplicitCellMeasure (P i) prior epsilon)) =
      affineNormalizeMeasure
        (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon)) := by
  let O := G.atlas.toOwnedCover
  have hcover : (⋃ p, (P p).cell) = target := by
    rw [← O.coverCertificate.refined_cover]
    apply iUnion_congr
    intro p
    exact (G.owned_cell_eq p).symm
  have hdisjoint :
      Pairwise (Function.onFun Disjoint (fun p => (P p).cell)) := by
    intro i j hij
    change Disjoint ((P i).cell) ((P j).cell)
    rw [← G.owned_cell_eq i, ← G.owned_cell_eq j]
    exact O.coverCertificate.refined_pairwise_disjoint hij
  have hsubset : ∀ p,
      HasAffineAlignedMeasurableSubsetCOV (P p) prior epsilon := by
    intro p
    exact O.termwise_localCOV p
  have hCOV : ∀ p,
      Measure.map (affineAlignedPhysicalToSelectedProduct (P p))
          (affineCorrectedExplicitCellMeasure (P p) prior epsilon) =
        affineLiveSelectedCellMeasure (P p) prior epsilon := by
    intro p
    exact (hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
      (P p) prior epsilon
      (measurable_affineAlignedPhysicalToSelectedProduct (P p))).mp (hsubset p)
  have hliveFinite :
      (∑' p, affineLiveSelectedCellMeasure (P p) prior epsilon Set.univ) ≠ ∞ := by
    exact tsum_affineLiveSelectedTotalMass_ne_top q hnonescape prior P
      hdisjoint hepsilon hsubset
  have hfinite :
      (∑' p, affineCorrectedExplicitCellMeasure
        (P p) prior epsilon Set.univ) ≠ ∞ := by
    rw [show (∑' p, affineCorrectedExplicitCellMeasure
        (P p) prior epsilon Set.univ) =
        ∑' p, affineLiveSelectedCellMeasure (P p) prior epsilon Set.univ by
      apply tsum_congr
      intro p
      exact (hsubset p).total_mass]
    exact hliveFinite
  refine ⟨hcover, ?_⟩
  exact affineAligned_dependentSigma_piecewise_COV_package P prior epsilon
    (affineAlignedCommonFallback P) (measurable_affineAlignedCommonFallback P)
    hCOV (fun p => affineCorrectedExplicitCellMeasure_compl_cell
      (P p) prior epsilon) hdisjoint
    ⟨G.positiveIndex, G.positive_mass⟩ hfinite

end
end VPSP.N1AffineGlobalLivePosteriorComposition20260924

#print axioms VPSP.N1AffineGlobalLivePosteriorComposition20260924.affineCorrectedExplicitCellMeasure_compl_cell
#print axioms VPSP.N1AffineGlobalLivePosteriorComposition20260924.pairSpecific_coverAware_global_live_posterior
