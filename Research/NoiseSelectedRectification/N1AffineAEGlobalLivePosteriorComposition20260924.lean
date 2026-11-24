import Research.NoiseSelectedRectification.N1AffineAEOwnedCoverAssembly20260924
import Research.NoiseSelectedRectification.N1AffineDependentSigmaCommonTarget20260924
import Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
import Research.NoiseSelectedRectification.N1AffineC1LivePositiveMassComposition20260924

/-!
# Measure-aware a.e. global affine live-posterior composition

This module records the smallest literal bridge between the a.e.-ownership
assembly and the registered global live-COV machinery.  The source measure
`μ` is deliberately arbitrary.  To use its owned restrictions as the actual
two-dimensional live source components, the caller must prove the explicit
same-measure identity

`μ.restrict (C.cell p) = affineCorrectedExplicitCellMeasure (P p) prior ε`.

This premise cannot be discharged from the existing `H¹` boundary-null
theorem: that theorem concerns one-dimensional zero-fibre cores, whereas the
right-hand side above is a density with respect to two-dimensional ambient
volume on a physical tube cell.  Keeping the identity visible prevents that
dimension change from being hidden in global composition.
-/

namespace VPSP.N1AffineAEGlobalLivePosteriorComposition20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineLiveMeasureCOVSubsetInterface20260924
open VPSP.N1AffineLiveSelectedTailMajorant20260924
open VPSP.N1AffineC1LivePositiveMassComposition20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineDependentSigmaCommonTarget20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev PairIndex := ℕ × ℕ

variable {q : ℕ}
variable {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  affineSheetNSRSSkeleton_hasLocalStratumOwnership}

/-- A measurable constant fallback into the dependent-Sigma target. -/
def affineAECommonFallback
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape) :
    Plane → AffineAlignedCommonSelectedTarget P :=
  fun _ => ⟨(0, 0), (0, 0)⟩

theorem measurable_affineAECommonFallback
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape) :
    Measurable (affineAECommonFallback P) :=
  measurable_const

/-- The a.e.-owned global caller.  `hcomponent` is the exact dimensional and
measure-theoretic handoff: no zero-fibre `H¹` component is silently replaced
by a two-dimensional corrected physical tube measure.

The conclusion identifies the original restricted source with the sum of
literal corrected tube measures and then transports its normalization to the
dependent-Sigma sum of literal live selected measures. -/
theorem ae_owned_global_live_posterior
    (μ : Measure Plane) (target : Set Plane)
    (P : PairIndex → AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (C : PairIndexedC1AEOwnedCover Plane μ target
      (fun p _ => HasAffineAlignedMeasurableSubsetCOV
        (P p) prior epsilon))
    (hcell : ∀ p, C.cell p = (P p).cell)
    (hcomponent : ∀ p, μ.restrict (C.cell p) =
      affineCorrectedExplicitCellMeasure (P p) prior epsilon) :
    μ.restrict target = Measure.sum (fun p =>
      affineCorrectedExplicitCellMeasure (P p) prior epsilon) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (affineCorrectedExplicitCellMeasure (P i) prior epsilon)
      (affineCorrectedExplicitCellMeasure (P j) prior epsilon)) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (affineAlignedCommonLiveMeasure P prior epsilon i)
      (affineAlignedCommonLiveMeasure P prior epsilon j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (μ.restrict target)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon))) ∧
    Measure.map
        (countablePiecewiseMap C.cell
          (affineAlignedCommonLocalMap P) (affineAECommonFallback P))
        (affineNormalizeMeasure (μ.restrict target)) =
      affineNormalizeMeasure
        (Measure.sum (affineAlignedCommonLiveMeasure P prior epsilon)) := by
  have hsubset : ∀ p,
      HasAffineAlignedMeasurableSubsetCOV (P p) prior epsilon :=
    C.termwise_localCOV
  have hdisjointP : Pairwise (Function.onFun Disjoint (fun p => (P p).cell)) := by
    intro i j hij
    change Disjoint ((P i).cell) ((P j).cell)
    rw [← hcell i, ← hcell j]
    exact C.cell_pairwise_disjoint hij
  have hliveFinite :
      (∑' p, affineLiveSelectedCellMeasure (P p) prior epsilon Set.univ) ≠ ∞ :=
    tsum_affineLiveSelectedTotalMass_ne_top q hnonescape prior P
      hdisjointP hepsilon hsubset
  have hfinite :
      (∑' p, μ.restrict (C.cell p) Set.univ) ≠ ∞ := by
    rw [show (∑' p, μ.restrict (C.cell p) Set.univ) =
        ∑' p, affineLiveSelectedCellMeasure (P p) prior epsilon Set.univ by
      apply tsum_congr
      intro p
      rw [hcomponent p]
      exact (hsubset p).total_mass]
    exact hliveFinite
  have hCOV : ∀ p,
      Measure.map (affineAlignedCommonLocalMap P p)
          (μ.restrict (C.cell p)) =
        affineAlignedCommonLiveMeasure P prior epsilon p := by
    intro p
    rw [hcomponent p]
    exact map_affineAlignedCommonLocalMap_eq_commonLiveMeasure
      P prior epsilon p
        ((hasAffineAlignedMeasurableSubsetCOV_iff_map_eq
          (P p) prior epsilon
          (VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924.measurable_affineAlignedPhysicalToSelectedProduct
            (P p))).mp (hsubset p))
  have hposOwned : ∃ p, 0 < μ.restrict (C.cell p) Set.univ := by
    refine ⟨(0, 0), ?_⟩
    rw [hcomponent (0, 0)]
    exact affineCorrectedExplicitCellMeasure_univ_pos
      (P (0, 0)) prior epsilon
  have H := C.piecewise_normalized_probability_COV_package
    (affineAlignedCommonLocalMap P) (affineAECommonFallback P)
    (affineAlignedCommonLiveMeasure P prior epsilon)
    (affineAlignedCommonTargetSupport P)
    (measurable_affineAlignedCommonLocalMap P)
    (measurable_affineAECommonFallback P) hCOV
    (affineAlignedCommonLiveMeasure_compl_support P prior epsilon)
    (pairwiseDisjoint_affineAlignedCommonTargetSupport P)
    hposOwned hfinite
  rcases H with ⟨hsource, hsourceSingular, htargetSingular,
    hsourceProbability, htargetProbability, hmap⟩
  have hsum : Measure.sum (fun p => μ.restrict (C.cell p)) =
      Measure.sum (fun p =>
        affineCorrectedExplicitCellMeasure (P p) prior epsilon) := by
    congr 1
    funext p
    exact hcomponent p
  have hsourceCorrected : μ.restrict target = Measure.sum (fun p =>
      affineCorrectedExplicitCellMeasure (P p) prior epsilon) :=
    hsource.trans hsum
  have hsourceCorrectedSingular : Pairwise fun i j => Measure.MutuallySingular
      (affineCorrectedExplicitCellMeasure (P i) prior epsilon)
      (affineCorrectedExplicitCellMeasure (P j) prior epsilon) := by
    intro i j hij
    rw [← hcomponent i, ← hcomponent j]
    exact hsourceSingular hij
  rw [← hsource] at hsourceProbability hmap
  exact ⟨hsourceCorrected, hsourceCorrectedSingular, htargetSingular,
    hsourceProbability, htargetProbability, hmap⟩

end
end VPSP.N1AffineAEGlobalLivePosteriorComposition20260924

#print axioms VPSP.N1AffineAEGlobalLivePosteriorComposition20260924.ae_owned_global_live_posterior
