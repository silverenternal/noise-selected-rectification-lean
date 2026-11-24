import Research.NoiseSelectedRectification.N2AffineDiskOneTimeIncidenceCharge20260927
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! Normalized standard-Gaussian selected tail from the actual affine
canonical Euclidean-disk incidence geometry. -/

namespace VPSP.N2AffineDiskGaussianSelectedTail20260927

open Set MeasureTheory ProbabilityTheory Filter Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.P2SublevelEvidencePowerLaw VPSP.P1EnergyGapComplement
open VPSP.N2AffineDiskIncidenceLocalization20260927
open VPSP.N2AffineDiskOneTimeIncidenceCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926

noncomputable section

/-- True Gaussian prior and residual likelihood on the actual least-index
cells of the canonical affine Euclidean-disk source family. The disk
localization and one-time incidence charge are proved upstream. -/
theorem exists_eventual_affineDisk_actualSelected_standardGaussian_tail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (affineSelectedGlobalCell hnonescape hne) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  let mu : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure mu := inferInstance
  let c : ℝ := eta / (2 * powerShellConstant 1)
  have hpShell : 0 < powerShellConstant 1 := powerShellConstant_pos 1
  have hc : 0 < c := div_pos heta (by positivity)
  obtain ⟨N, δ, hδ, hcharge⟩ :=
    exists_initial_affineDisk_incidenceTube_standardGaussian_le_small_rankOne
      hnonescape hne hc
  have hrho : Measurable (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  have hcell : ∀ n, MeasurableSet (affineSelectedGlobalCell hnonescape hne n) := by
    intro n
    exact measurableSet_affineSelectedGlobalCell hnonescape hne n
  have htail : MeasurableSet (allocatedTail (affineSelectedGlobalCell hnonescape hne) N) :=
    measurableSet_allocatedTail _ hcell N
  have hsub : ∀ t : ℝ, 0 < t → t ≤ (δ / 2) / 2 →
      mu.real (allocatedTail (affineSelectedGlobalCell hnonescape hne) N ∩
        {p | |p.1| ≤ t}) ≤ c * t := by
    intro t ht htdelta
    have hsmall : 2 * t < δ := by linarith
    have hmono := measureReal_mono
      (affine_selected_tail_sublevel_subset_incidenceTube hnonescape hne N ht)
      (measure_ne_top mu _)
    exact hmono.trans (hcharge t ht hsmall)
  have htailExp := rescaled_energyGap_tail_tendsto_zero
    (sq_pos_of_pos (half_pos (half_pos hδ))) 1
  have htailSmall : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon < eta / 2 := by
    simpa only [pow_one] using
      htailExp.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < eta / 2))
  refine ⟨N, ?_⟩
  filter_upwards [htailSmall, self_mem_nhdsWithin] with epsilon hExp hepsilon
  have hbound := restricted_gaussianEvidence_le_power_add_exponential
    mu (fun p : ℝ × ℝ => |p.1|) hrho (fun _ => abs_nonneg _)
    (allocatedTail (affineSelectedGlobalCell hnonescape hne) N) htail
    (half_pos hδ) 1 (by simpa only [pow_one] using hsub) hepsilon
  have hdiv := div_le_div_of_nonneg_right hbound hepsilon.le
  have hcEq : powerShellConstant 1 * c = eta / 2 := by
    dsimp [c]
    field_simp [ne_of_gt (powerShellConstant_pos 1)]
  change (∫ p in allocatedTail (affineSelectedGlobalCell hnonescape hne) N,
      gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon < eta
  calc
    (∫ p in allocatedTail (affineSelectedGlobalCell hnonescape hne) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon ≤
        (powerShellConstant 1 * c * epsilon +
          Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2))) / epsilon := by
      simpa only [pow_one] using hdiv
    _ = eta / 2 +
        Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon := by
      rw [add_div, mul_div_cancel_right₀ _ hepsilon.ne', hcEq]
    _ < eta := by linarith

/-- The same disk-incidence conclusion written with the original ambient
canonical selected cells inside the exact global affine coordinate image. -/
theorem exists_eventual_original_affine_canonical_cell_image_tail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail
          (fun n => affineSheetGlobalProductCoordinate ''
            nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility
              affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  exact exists_eventual_affineDisk_actualSelected_standardGaussian_tail
    hnonescape hne heta

end
end VPSP.N2AffineDiskGaussianSelectedTail20260927

#print axioms VPSP.N2AffineDiskGaussianSelectedTail20260927.exists_eventual_affineDisk_actualSelected_standardGaussian_tail

#print axioms VPSP.N2AffineDiskGaussianSelectedTail20260927.exists_eventual_original_affine_canonical_cell_image_tail
