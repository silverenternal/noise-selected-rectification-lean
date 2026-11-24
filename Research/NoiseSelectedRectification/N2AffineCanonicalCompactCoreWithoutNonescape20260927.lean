import Research.NoiseSelectedRectification.N2AffineCanonicalSourceVsProductBall20260927
import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926
import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924

/-! Finite original canonical source coverage of a compact affine zero-line
core, with no near-level nonescape premise or selected near-level allocation. -/

namespace VPSP.N2AffineCanonicalCompactCoreWithoutNonescape20260927

open Set Metric MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N1AffineActualPosteriorProductFactorization20260924

noncomputable section

/-- The physical image of one original canonical Euclidean source ball;
these indices exist before any near-level allocation is chosen. -/
def affineRawCanonicalPhysicalSource
    (i : CanonicalSourceIndex affineSheetNSRSSkeleton) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    canonicalSourceOfIndex affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership i

theorem isOpen_affineRawCanonicalPhysicalSource
    (i : CanonicalSourceIndex affineSheetNSRSSkeleton) :
    IsOpen (affineRawCanonicalPhysicalSource i) := by
  exact (isOpen_canonicalSourceOfIndex affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership i).preimage
      continuous_affineSheetGlobalProductCoordinateInv

/-- The original canonical source balls cover every point of the full affine
zero line, independently of a nonescape witness. -/
theorem affine_zeroLine_subset_rawCanonicalPhysicalSources :
    ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ⊆
      ⋃ i : CanonicalSourceIndex affineSheetNSRSSkeleton,
        affineRawCanonicalPhysicalSource i := by
  rintro ⟨a, t⟩ ⟨ha, _⟩
  have ha' : a = 0 := by simpa using ha
  subst a
  have hzero : affineSheetGlobalProductCoordinateInv (0, t) ∈
      affineSheetNSRSSkeleton.zeroFibre := by
    change affineSheetNSRSSkeleton.residual
      (affineSheetGlobalProductCoordinateInv (0, t)) = 0
    rw [affineSheet_residual_globalInv]
    ext j
    fin_cases j
    simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine]
  have hregion := zeroFibre_subset_canonicalPhysicalRegion
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hzero
  rcases Set.mem_iUnion.mp hregion with ⟨alpha, hregion⟩
  rcases Set.mem_iUnion.mp hregion with ⟨x, hx⟩
  exact Set.mem_iUnion.mpr ⟨⟨alpha, x⟩, hx⟩

/-- Compact tangent cores are covered by a finite head of literal original
canonical source balls with one positive uniform normal thickness. -/
theorem exists_finite_rawCanonical_source_tube_of_compact
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ head : Finset (CanonicalSourceIndex affineSheetNSRSSkeleton),
      ∃ δ : ℝ, 0 < δ ∧
        (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
          ⋃ i ∈ head, affineRawCanonicalPhysicalSource i := by
  let V : CanonicalSourceIndex affineSheetNSRSSkeleton → Set ℝ :=
    fun i => (fun t : ℝ => ((0 : ℝ), t)) ⁻¹' affineRawCanonicalPhysicalSource i
  have hVopen : ∀ i, IsOpen (V i) := by
    intro i
    exact (isOpen_affineRawCanonicalPhysicalSource i).preimage
      (continuous_const.prodMk continuous_id)
  have hVcover : K ⊆ ⋃ i, V i := by
    intro t ht
    have h := affine_zeroLine_subset_rawCanonicalPhysicalSources
      (show ((0 : ℝ), t) ∈ ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ from ⟨rfl, trivial⟩)
    simpa [V] using h
  obtain ⟨head, hhead⟩ := hK.elim_finite_subcover V hVopen hVcover
  let W : Set (ℝ × ℝ) := ⋃ i ∈ head, affineRawCanonicalPhysicalSource i
  have hWopen : IsOpen W := isOpen_biUnion fun i _ =>
    isOpen_affineRawCanonicalPhysicalSource i
  have hcore : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    have ha' : a = 0 := by simpa using ha
    subst a
    simpa [W, V] using hhead ht
  obtain ⟨N, T, hNopen, _hTopen, h0N, hKT, hNT⟩ :=
    generalized_tube_lemma isCompact_singleton hK hWopen hcore
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hNopen 0
    (h0N (Set.mem_singleton 0))
  exact ⟨head, δ, hδ, fun p hp => hNT ⟨hball hp.1, hKT hp.2⟩⟩

private theorem affine_residual_globalInv_norm_eq_abs (a t : ℝ) :
    ‖affineSheetNSRSSkeleton.residual
      (affineSheetGlobalProductCoordinateInv (a, t))‖ = |a| := by
  rw [affineSheet_residual_globalInv]
  have hsq : ‖VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine a‖ ^ 2 = a ^ 2 := by
    simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine,
      EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg a)]
  nlinarith [norm_nonneg (VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine a),
    abs_nonneg a, sq_abs a]

/-- Exact remaining global gate: canonical nonescape is equivalent to one
uniform physical normal strip contained in the *actual* canonical region. -/
theorem affine_canonical_nonescape_iff_uniform_physical_strip :
    HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership ↔
    ∃ r : ℝ, 0 < r ∧ ∀ p : ℝ × ℝ, |p.1| < r →
      affineSheetGlobalProductCoordinateInv p ∈
        canonicalPhysicalRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  constructor
  · rintro ⟨r, hr, hregion⟩
    refine ⟨r, hr, ?_⟩
    intro p hp
    apply hregion
    rw [affine_residual_globalInv_norm_eq_abs]
    exact hp
  · rintro ⟨r, hr, hstrip⟩
    refine ⟨r, hr, ?_⟩
    intro z hz
    let p := affineSheetGlobalProductCoordinate z
    have hp : |p.1| < r := by
      have h : affineSheetGlobalProductCoordinateInv p = z :=
        affineSheetGlobalProductCoordinate_left_inv z
      rw [← h] at hz
      rw [affine_residual_globalInv_norm_eq_abs] at hz
      exact hz
    have hregion := hstrip p hp
    rwa [affineSheetGlobalProductCoordinate_left_inv] at hregion

end
end VPSP.N2AffineCanonicalCompactCoreWithoutNonescape20260927

#print axioms VPSP.N2AffineCanonicalCompactCoreWithoutNonescape20260927.affine_zeroLine_subset_rawCanonicalPhysicalSources
#print axioms VPSP.N2AffineCanonicalCompactCoreWithoutNonescape20260927.exists_finite_rawCanonical_source_tube_of_compact

#print axioms VPSP.N2AffineCanonicalCompactCoreWithoutNonescape20260927.affine_canonical_nonescape_iff_uniform_physical_strip
