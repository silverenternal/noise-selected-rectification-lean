import Research.NoiseSelectedRectification.N2AffineHausdorffImageReassembly20260926
import Research.NoiseSelectedRectification.N2DisjointOwnerFiberMeasureBudget20260926

/-!
# Affine fixed-slice/coarea instance without an external area certificate

The horizontal affine parametrization is an isometry from `ℝ` onto the
literal affine zero fibre.  For a compact measurable real slice, its image
therefore has exactly the same one-dimensional Hausdorff measure as the
source volume.  This gives a concrete owner-fibre budget without asking the
caller to provide an `ExternalInjectiveAreaCertificate` or an external area
formula.  It is scoped to this affine isometry and makes no generic
nonlinear coarea claim.
-/
namespace VPSP.N2AffineFixedSliceCoareaInstance20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924

noncomputable section

/-- A compact source slice has exactly its source volume as the physical
one-dimensional Hausdorff measure of its affine horizontal image. -/
theorem volume_affineSheetHorizontalParam_image_eq_H1
    (K : Set ℝ) (hK : IsCompact K) :
    volume K =
      Measure.euclideanHausdorffMeasure 1
        (affineSheetHorizontalParam '' K) := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hKi : MeasurableSet (affineSheetHorizontalParam '' K) :=
    (hK.image affineSheetHorizontalParam_isometry.continuous).measurableSet
  have hsub : affineSheetHorizontalParam '' K ⊆
      affineSheetNSRSSkeleton.zeroFibre := by
    intro z hz
    rcases hz with ⟨s, hs, rfl⟩
    rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
    exact ⟨s, rfl⟩
  have hmap := congrArg (fun μ : Measure (NSRSAmbient 2) =>
      μ (affineSheetHorizontalParam '' K))
    map_euclideanHausdorffMeasure_affineSheetHorizontalParam
  rw [Measure.map_apply_of_aemeasurable
      affineSheetHorizontalParam_isometry.continuous.measurable.aemeasurable hKi,
    Measure.restrict_apply hKi, inter_eq_left.mpr hsub] at hmap
  rw [affineSheetHorizontalParam_isometry.injective.preimage_image] at hmap
  simpa [euclideanHausdorffMeasure_one_real_eq_volume] using hmap

/-- Compact affine slices charged to pairwise-disjoint owner regions obey the
usual repeated-owner Hausdorff budget.  The only geometric input is the
explicit affine isometry above; no external area certificate is requested. -/
theorem tsum_volume_affineSlice_fiber_le_owner_region
    {ι : Type*} [Countable ι]
    (K : ℕ → Set ℝ)
    (label : ℕ → ι) (ownerRegion : ι → Set (NSRSAmbient 2))
    [DecidableEq ι]
    (hK : ∀ n, IsCompact (K n))
    (hKdisj : Pairwise (Function.onFun Disjoint K))
    (hsub : ∀ n, affineSheetHorizontalParam '' K n ⊆ ownerRegion (label n)) :
    ∀ a, (∑' b : (label ⁻¹' ({a} : Set ι)), volume (K (b : ℕ))) ≤
      Measure.euclideanHausdorffMeasure 1 (ownerRegion a) := by
  intro a
  have himageMeas : ∀ n, MeasurableSet
      (affineSheetHorizontalParam '' K n) := by
    intro n
    exact (hK n).image affineSheetHorizontalParam_isometry.continuous |>.measurableSet
  have himageDisj : Pairwise (Function.onFun Disjoint
      (fun n => affineSheetHorizontalParam '' K n)) := by
    intro n m hnm
    exact (Set.disjoint_image_iff affineSheetHorizontalParam_isometry.injective).2
      (hKdisj hnm)
  have himageSub : ∀ n, affineSheetHorizontalParam '' K n ⊆
      ownerRegion (label n) := by
    intro n z hz
    exact hsub n hz
  have hbudget := N2DisjointOwnerFiberMeasureBudget20260926.tsum_measure_fiber_le_owner_region
    (Measure.euclideanHausdorffMeasure 1)
    (fun n => affineSheetHorizontalParam '' K n) label ownerRegion
    himageMeas himageDisj himageSub a
  calc
    (∑' b : (label ⁻¹' ({a} : Set ι)), volume (K (b : ℕ))) =
        ∑' b : (label ⁻¹' ({a} : Set ι)),
          Measure.euclideanHausdorffMeasure 1
            (affineSheetHorizontalParam '' K (b : ℕ)) := by
      apply tsum_congr
      intro b
      exact volume_affineSheetHorizontalParam_image_eq_H1 (K (b : ℕ)) (hK (b : ℕ))
    _ ≤ Measure.euclideanHausdorffMeasure 1 (ownerRegion a) := hbudget

end
end VPSP.N2AffineFixedSliceCoareaInstance20260926

#print axioms VPSP.N2AffineFixedSliceCoareaInstance20260926.volume_affineSheetHorizontalParam_image_eq_H1
#print axioms VPSP.N2AffineFixedSliceCoareaInstance20260926.tsum_volume_affineSlice_fiber_le_owner_region
