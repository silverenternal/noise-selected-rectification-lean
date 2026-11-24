import Research.NoiseSelectedRectification.N2GenericStandardGaussianNormalSmallBall20260927
import Research.NoiseSelectedRectification.N2AffineDiskIncidenceLocalization20260927
import Research.NoiseSelectedRectification.N2AffineSelectedCompactCoreSourceTube20260926
import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926

/-! The generic common-frame retraction theorem applied to the original
near-level affine canonical disk allocation. -/

namespace VPSP.N2AffineGenericRetractionInstantiation20260927

open Set Metric MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2AffineSelectedCompactCoreSourceTube20260926
open VPSP.N2AffineCanonicalSourceVsProductBall20260927
open VPSP.N2AffineDiskIncidenceLocalization20260927
open VPSP.N2GenericRetractionCommonFrameTail20260927
open VPSP.N2GenericStandardGaussianNormalSmallBall20260927
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

/-- Tightness of the actual Gaussian physical tangent marginal, in the real
measure format required by the generic rank-one tail theorem. -/
theorem affine_standardGaussian_tangent_tight :
    ∀ theta : ℝ, 0 < theta →
      ∃ K : Set ℝ, IsCompact K ∧ (gaussianReal 0 1).real Kᶜ ≤ theta := by
  intro theta htheta
  obtain ⟨K, hK, hbound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
      (ENNReal.ofReal theta) (ENNReal.ofReal_pos.mpr htheta)
  refine ⟨K, hK, ?_⟩
  have h := hbound (gaussianReal 0 1) rfl
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [Measure.real, ENNReal.toReal_ofReal htheta.le] using hreal

/-- Every original selected point retracts to the zero line inside its own
canonical source; the displacement is exactly its physical normal residual. -/
theorem affine_selected_source_retraction
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ disjointifyCover
      (affineCanonicalPhysicalSource hnonescape hne) n) :
    ((0 : ℝ), p.2) ∈ affineCanonicalPhysicalSource hnonescape hne n ∧
      dist p ((0 : ℝ), p.2) = |p.1| := by
  constructor
  · exact affine_projection_mem_canonical_physical_source hnonescape hne n hp.1
  · rw [Prod.dist_eq]
    simp

/-- The generic source-retraction tail theorem now applies with the genuine
common-frame Gaussian prior and the original least-index affine cells. -/
theorem exists_eventual_affine_selected_tail_via_generic_retraction
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (affineSelectedGlobalCell hnonescape hne) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  let U := affineCanonicalPhysicalSource hnonescape hne
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).preimage
      continuous_affineSheetGlobalProductCoordinateInv
  have hcell : ∀ n, MeasurableSet (disjointifyCover U n) := by
    intro n
    rw [← affine_selected_global_cell_eq_disjointify_physical_source hnonescape hne n]
    exact measurableSet_affineSelectedGlobalCell hnonescape hne n
  have hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, U n := by
    intro s
    have hzero : affineSheetGlobalProductCoordinateInv (0, s) ∈
        affineSheetNSRSSkeleton.zeroFibre := by
      change affineSheetNSRSSkeleton.residual
        (affineSheetGlobalProductCoordinateInv (0, s)) = 0
      rw [affineSheet_residual_globalInv]
      ext j
      fin_cases j
      simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine]
    have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hzero
    rcases Set.mem_iUnion.mp hregion with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn.1⟩
  have hresult := exists_eventual_selected_gaussian_tail_of_source_retraction
    U hopen hcell (0 : ℝ) hcover
    (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) (fun p : ℝ × ℝ => |p.1|)
    (by fun_prop) (fun p => abs_nonneg p.1)
    (fun n p hp => (affine_selected_source_retraction hnonescape hne n hp).1)
    (fun _ _ _ => rfl)
    (kappa := 1) (by norm_num)
    (fun n p hp => by
      rw [(affine_selected_source_retraction hnonescape hne n hp).2]
      simp)
    (gaussianReal 0 1) (gaussianReal 0 1) 1
    standardGaussianNormalBallCoefficient
    standardGaussianNormalBallCoefficient_nonneg
    standardGaussian_normal_small_ball affine_standardGaussian_tangent_tight heta
  have hfamilies : disjointifyCover U = affineSelectedGlobalCell hnonescape hne := by
    funext n
    exact (affine_selected_global_cell_eq_disjointify_physical_source hnonescape hne n).symm
  rw [hfamilies] at hresult
  simpa only [pow_one] using hresult

/-- A single certificate for the ambient affine prior's common frame and the
original canonical selected-cell Gaussian tail in that frame. -/
theorem affine_actual_prior_frame_and_selected_tail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    Measure.map affineSheetGlobalProductCoordinate affineSheetStandardGaussianPrior =
      (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
    (∀ epsilon : ℝ, Measure.map affineSheetGlobalProductCoordinate
      (affineSheetStandardGaussianPrior.withDensity (fun z => ENNReal.ofReal
        (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z))) =
      (affineActualNormalLikelihoodFactor epsilon).prod (gaussianReal 0 1)) ∧
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (affineSelectedGlobalCell hnonescape hne) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  exact ⟨map_affineSheetGlobalProductCoordinate_standardGaussianPrior,
    map_affine_fullLikelihood_eq_normal_prod_physicalTangent,
    exists_eventual_affine_selected_tail_via_generic_retraction hnonescape hne heta⟩

end
end VPSP.N2AffineGenericRetractionInstantiation20260927

#print axioms VPSP.N2AffineGenericRetractionInstantiation20260927.affine_standardGaussian_tangent_tight
#print axioms VPSP.N2AffineGenericRetractionInstantiation20260927.affine_selected_source_retraction
#print axioms VPSP.N2AffineGenericRetractionInstantiation20260927.exists_eventual_affine_selected_tail_via_generic_retraction

#print axioms VPSP.N2AffineGenericRetractionInstantiation20260927.affine_actual_prior_frame_and_selected_tail
