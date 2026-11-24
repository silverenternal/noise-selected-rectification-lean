import Research.NoiseSelectedRectification.N1AffineCandidateUnionCompactHeadThickness20260924
import Research.NoiseSelectedRectification.N1AffineCanonicalBoundaryHausdorffNull20260924
import Research.NoiseSelectedRectification.N1AffineAEOwnedCoverAssembly20260924
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# A Gaussian-large compact head inside the affine safe-core candidate union

This file converts the proved ambient `H¹`-a.e. coverage of the affine zero
fibre into full measure for the standard Gaussian tangent law.  Inner
regularity then supplies, for every positive error, a compact subset of the
literal open candidate union.  The existing compact thickening theorem turns
that compact head into one positive ambient tube.
-/

namespace VPSP.N1AffineSafeCoreGaussianCompactHead20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineCandidateUnionCompactHeadThickness20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Standard one-dimensional Gaussian measure transported to the horizontal
affine zero fibre. -/
def affineTangentStandardGaussian : Measure Plane :=
  Measure.map affineSheetHorizontalParam (gaussianReal 0 1)

instance : IsProbabilityMeasure affineTangentStandardGaussian :=
  Measure.isProbabilityMeasure_map
    affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable

/-- The transported standard Gaussian is absolutely continuous with respect
to intrinsic `H¹` restricted to the affine zero fibre. -/
theorem affineTangentStandardGaussian_absolutelyContinuous_H1_restrict :
    affineTangentStandardGaussian ≪
      (Measure.euclideanHausdorffMeasure 1 : Measure Plane).restrict
        affineSheetNSRSSkeleton.zeroFibre := by
  rw [affineTangentStandardGaussian,
    ← map_euclideanHausdorffMeasure_affineSheetHorizontalParam,
    euclideanHausdorffMeasure_one_real_eq_volume]
  apply MeasurableEmbedding.absolutelyContinuous_map
  · exact affineSheetHorizontalParam_isometry.continuous.measurableEmbedding
      affineSheetHorizontalParam_isometry.injective
  · exact gaussianReal_absolutelyContinuous 0 (by norm_num)

/-- The literal refined candidate union has full transported standard
Gaussian tangent mass.  This is the measure-theoretic replacement for the
false setwise claim that safe relative interiors cover every boundary point. -/
theorem affineTangentStandardGaussian_candidateUnion_compl
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineTangentStandardGaussian
      (affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ = 0 := by
  let H1 : Measure Plane := Measure.euclideanHausdorffMeasure 1
  let Z : Set Plane := affineSheetNSRSSkeleton.zeroFibre
  let coreUnion : Set Plane :=
    ⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let candidate : Set Plane := affineC1LivePhysicalCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
  have hZ : MeasurableSet Z := by
    rw [show Z = affineSheetNSRSSkeleton.stratum () by
      exact affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  have hsafeH1 : ∀ᵐ x ∂H1, x ∈ Z → x ∈ coreUnion := by
    exact ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null
      A hnonescape hne H1
        (euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder
          hnonescape hne)
  have hsafeRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ Z → x ∈ coreUnion :=
    Measure.absolutelyContinuous_restrict.ae_le hsafeH1
  have hZRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ Z := ae_restrict_mem hZ
  have hcoreRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ coreUnion := by
    filter_upwards [hsafeRestrict, hZRestrict] with x hs hz
    exact hs hz
  have hcoreGaussian : ∀ᵐ x ∂affineTangentStandardGaussian, x ∈ coreUnion :=
    affineTangentStandardGaussian_absolutelyContinuous_H1_restrict.ae_le
      hcoreRestrict
  have hcandidate : ∀ᵐ x ∂affineTangentStandardGaussian, x ∈ candidate := by
    filter_upwards [hcoreGaussian] with x hx
    exact iUnion_coreCrossImage_subset_affineC1LivePhysicalCandidateUnion
      prior hepsilon hx
  apply ae_iff.mp
  simpa only [candidate, Set.mem_compl_iff, not_not, setOf_mem_eq] using hcandidate

/-- For every positive error, the open candidate union contains a compact
head whose complement has smaller standard Gaussian tangent mass. -/
theorem exists_compact_gaussianLarge_subset_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ head : Set Plane,
      IsCompact head ∧
      head ⊆ affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon ∧
      affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta := by
  let candidate : Set Plane := affineC1LivePhysicalCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
  have hopen : IsOpen candidate := isOpen_affineC1LivePhysicalCandidateUnion prior hepsilon
  have hfinite : affineTangentStandardGaussian candidate ≠ ∞ :=
    measure_ne_top _ _
  obtain ⟨head, hhead, hcompact, hdiff⟩ :=
    hopen.measurableSet.exists_isCompact_sdiff_lt hfinite
      (show ENNReal.ofReal eta ≠ 0 by positivity)
  have hfull : affineTangentStandardGaussian candidateᶜ = 0 :=
    affineTangentStandardGaussian_candidateUnion_compl prior hepsilon
  have haeCandidate : ∀ᵐ x ∂affineTangentStandardGaussian, x ∈ candidate := by
    apply ae_iff.mpr
    change affineTangentStandardGaussian candidateᶜ = 0
    exact hfull
  have heq : ∀ᵐ x ∂affineTangentStandardGaussian,
      x ∈ candidate \ head ↔ x ∈ headᶜ := by
    filter_upwards [haeCandidate] with x hx
    simp only [Set.mem_sdiff, Set.mem_compl_iff, hx, true_and]
  have heq' : (candidate \ head : Set Plane) =ᵐ[affineTangentStandardGaussian]
      (headᶜ : Set Plane) := heq.mono fun _ hx => propext hx
  have hmeasure : affineTangentStandardGaussian (candidate \ head) =
      affineTangentStandardGaussian headᶜ := measure_congr heq'
  refine ⟨head, hcompact, hhead, ?_⟩
  exact hmeasure ▸ hdiff

/-- Gaussian-large compact selection followed by the existing compact
thickening theorem.  The resulting thickness is an ambient two-dimensional
one and lies in the same literal candidate union. -/
theorem exists_gaussianLarge_compactHead_with_thickening
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ head : Set Plane, ∃ delta : ℝ,
      IsCompact head ∧
      affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta ∧
      0 < delta ∧
      thickening delta head ⊆ affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  obtain ⟨head, hcompact, hhead, hmass⟩ :=
    exists_compact_gaussianLarge_subset_candidateUnion prior hepsilon heta
  obtain ⟨delta, hdelta, htube⟩ :=
    exists_compactHead_thickening_subset_candidateUnion
      prior hepsilon hcompact hhead
  exact ⟨head, delta, hcompact, hmass, hdelta, htube⟩

end
end VPSP.N1AffineSafeCoreGaussianCompactHead20260924

#print axioms VPSP.N1AffineSafeCoreGaussianCompactHead20260924.affineTangentStandardGaussian_absolutelyContinuous_H1_restrict
#print axioms VPSP.N1AffineSafeCoreGaussianCompactHead20260924.affineTangentStandardGaussian_candidateUnion_compl
#print axioms VPSP.N1AffineSafeCoreGaussianCompactHead20260924.exists_compact_gaussianLarge_subset_candidateUnion
#print axioms VPSP.N1AffineSafeCoreGaussianCompactHead20260924.exists_gaussianLarge_compactHead_with_thickening
