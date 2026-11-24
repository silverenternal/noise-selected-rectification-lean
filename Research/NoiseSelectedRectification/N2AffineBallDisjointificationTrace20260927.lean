import Research.NoiseSelectedRectification.N2AffineCertifiedCellActualLimit20260927
import Research.NoiseSelectedRectification.N1AffineSourceSphereFinite20260926

/-! Finite zero-fibre frontier of a least-index allocation from literal
ambient balls. This is the provenance missing from the abstract certified
allocation structure, but present in its concrete construction. -/

namespace VPSP.N2AffineBallDisjointificationTrace20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineSourceSphereFinite20260926
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2AffineCertifiedCellTraceDCT20260927
open VPSP.N3FixedCellIndicatorStability20260926
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N2AffineCertifiedCellActualLimit20260927
open VPSP.P2NormalOnlyAffineRescaling

noncomputable section

abbrev Plane := NSRSAmbient 2

def ballParent (center : ℕ → Plane) (radius : ℕ → ℝ) (n : ℕ) : Set Plane :=
  Metric.ball (center n) (radius n)

/-- The two same-centre balls in the actual refined source/window
construction collapse to one literal ball, even before choosing a cover. -/
theorem sameCenter_ball_inter_eq_ball_min (z : Plane) (r s : ℝ) :
    Metric.ball z r ∩ Metric.ball z s = Metric.ball z (min r s) := by
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_ball, lt_min_iff]

theorem finite_horizontal_ballParent_frontier_trace
    (center : ℕ → Plane) (radius : ℕ → ℝ) (n : ℕ) :
    Set.Finite {t : ℝ | affineSheetHorizontalParam t ∈
      frontier (ballParent center radius n)} := by
  apply (finite_horizontal_preimage_sphere (center n) (radius n)).subset
  intro t ht
  exact Metric.frontier_ball_subset_sphere ht

private theorem finite_frontier_union_trace
    (f : ℝ → Plane) (S T : Set Plane)
    (hS : Set.Finite {t : ℝ | f t ∈ frontier S})
    (hT : Set.Finite {t : ℝ | f t ∈ frontier T}) :
    Set.Finite {t : ℝ | f t ∈ frontier (S ∪ T)} := by
  apply (hS.union hT).subset
  intro t ht
  have hh := frontier_union_subset S T ht
  rcases hh with hh | hh
  · exact Or.inl hh.1
  · exact Or.inr hh.2

private theorem finite_frontier_diff_trace
    (f : ℝ → Plane) (S T : Set Plane)
    (hS : Set.Finite {t : ℝ | f t ∈ frontier S})
    (hT : Set.Finite {t : ℝ | f t ∈ frontier T}) :
    Set.Finite {t : ℝ | f t ∈ frontier (S \ T)} := by
  apply (hS.union hT).subset
  intro t ht
  have hh := frontier_inter_subset S Tᶜ (show f t ∈ frontier (S ∩ Tᶜ) by
    change f t ∈ frontier (S \ T) at ht
    simpa only [Set.sdiff_eq] using ht)
  rcases hh with hh | hh
  · exact Or.inl hh.1
  · exact Or.inr (by change f t ∈ frontier T; simpa only [frontier_compl] using hh.2)

theorem finite_horizontal_ballHead_frontier_trace
    (center : ℕ → Plane) (radius : ℕ → ℝ) (n : ℕ) :
    Set.Finite {t : ℝ | affineSheetHorizontalParam t ∈ frontier
      (⋃ k ∈ (Finset.range n : Set ℕ), ballParent center radius k)} := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := finite_frontier_union_trace affineSheetHorizontalParam _ _ ih
        (finite_horizontal_ballParent_frontier_trace center radius n)
      convert h using 2
      ext x
      simp only [Finset.range_add_one, Finset.coe_insert, Set.biUnion_insert]
      rw [Set.union_comm]

/-- Every cell of a priority-disjointified ball cover has only finitely many
frontier points on the true affine zero fibre. -/
theorem finite_horizontal_disjointifiedBall_frontier_trace
    (center : ℕ → Plane) (radius : ℕ → ℝ) (n : ℕ) :
    Set.Finite {t : ℝ | affineSheetHorizontalParam t ∈ frontier
      (disjointifyCover (ballParent center radius) n)} := by
  unfold disjointifyCover
  exact finite_frontier_diff_trace affineSheetHorizontalParam _ _
    (finite_horizontal_ballParent_frontier_trace center radius n)
    (finite_horizontal_ballHead_frontier_trace center radius n)

/-- A finite horizontal frontier trace is sufficient for the exact a.e.
normal-ray indicator condition used by the affine likelihood DCT. -/
theorem hasAENormalIndicatorTrace_of_finite_horizontal_frontier
    (S : Set Plane)
    (hfinite : Set.Finite {t : ℝ | affineSheetHorizontalParam t ∈ frontier S}) :
    HasAENormalIndicatorTrace (affineSheetGlobalProductCoordinateInv ⁻¹' S) := by
  classical
  have hgood : ∀ᵐ t : ℝ ∂volume,
      affineSheetHorizontalParam t ∉ frontier S := by
    rw [ae_iff]
    simpa only [Set.compl_setOf, not_not] using hfinite.measure_zero volume
  have hgoodProd : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      affineSheetHorizontalParam p.2 ∉ frontier S := by
    have hm : MeasurableSet {p : ℝ × ℝ |
        affineSheetHorizontalParam p.2 ∉ frontier S} := by
      exact isClosed_frontier.isOpen_compl.measurableSet.preimage
        (affineSheetHorizontalParam_isometry.continuous.comp continuous_snd).measurable
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact Filter.Eventually.of_forall (fun u => hgood)
  filter_upwards [hgoodProd] with p hp
  have hid : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpath : Tendsto (fun epsilon : ℝ =>
      affineSheetGlobalProductCoordinateInv (normalAffine 0 epsilon p))
      (𝓝[>] (0 : ℝ)) (𝓝 (affineSheetHorizontalParam p.2)) := by
    have hpair : Tendsto (fun epsilon : ℝ => normalAffine 0 epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), p.2)) := by
      simpa only [normalAffine, zero_add, smul_eq_mul, zero_mul] using
        (hid.mul_const p.1).prodMk_nhds
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => p.2)
            (𝓝[>] (0 : ℝ)) (𝓝 p.2))
    have hcomp :=
      continuous_affineSheetGlobalProductCoordinateInv.continuousAt.tendsto.comp hpair
    rw [affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam] at hcomp
    exact hcomp
  have hstable : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (affineSheetGlobalProductCoordinateInv (normalAffine 0 epsilon p) ∈ S ↔
        affineSheetHorizontalParam p.2 ∈ S) := by
    by_cases h0 : affineSheetHorizontalParam p.2 ∈ S
    · have hi : affineSheetHorizontalParam p.2 ∈ interior S :=
        (mem_interior_iff_notMem_frontier h0).2 hp
      filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
      exact iff_of_true (interior_subset he) h0
    · have hpc : affineSheetHorizontalParam p.2 ∈ Sᶜ := h0
      have hfc : affineSheetHorizontalParam p.2 ∉ frontier Sᶜ := by
        simpa only [frontier_compl] using hp
      have hi : affineSheetHorizontalParam p.2 ∈ interior Sᶜ :=
        (mem_interior_iff_notMem_frontier hpc).2 hfc
      filter_upwards [hpath.eventually (IsOpen.mem_nhds isOpen_interior hi)] with epsilon he
      exact iff_of_false (fun h => (interior_subset he) h) h0
  apply tendsto_const_nhds.congr'
  filter_upwards [hstable] with epsilon he
  by_cases h0 : affineSheetHorizontalParam p.2 ∈ S
  · have hε := he.mpr h0
    simp [h0, hε, affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam]
  · have hε : affineSheetGlobalProductCoordinateInv (normalAffine 0 epsilon p) ∉ S := by
      intro hm
      exact h0 (he.mp hm)
    simp [h0, hε, affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam]

theorem hasAENormalIndicatorTrace_disjointifiedBall
    (center : ℕ → Plane) (radius : ℕ → ℝ) (n : ℕ) :
    HasAENormalIndicatorTrace
      (affineSheetGlobalProductCoordinateInv ⁻¹'
        disjointifyCover (ballParent center radius) n) :=
  hasAENormalIndicatorTrace_of_finite_horizontal_frontier _
    (finite_horizontal_disjointifiedBall_frontier_trace center radius n)

/-- If a certified allocation retains its concrete ball-parent provenance,
all its actual fixed-cell likelihood limits follow without a separately
assumed a.e. trace. -/
theorem tendsto_certifiedCell_of_ballParent_provenance
    (A : VPSP.N1CertifiedRadiusAnchoredAllocation20260925.CertifiedRadiusAnchoredSliceAllocation
      affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (center : ℕ → Plane) (radius : ℕ → ℝ)
    (hball : ∀ i, A.anchored.ambientCell i =
      disjointifyCover (ballParent center radius) i) (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in A.anchored.ambientCell i,
        VPSP.P2NSRSCanonicalComplementSuppression.residualGaussianLikelihood
          affineSheetNSRSSkeleton epsilon z
          ∂VPSP.G2_2AffineSheetGaussianPrior20260923.affineSheetStandardGaussianPrior) /
        epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (VPSP.N2AffineCertifiedPhysicalCoefficient20260927.affineCertifiedPhysicalCoefficient
        A i).toReal) := by
  apply tendsto_affine_certifiedCell_likelihood_div_epsilon
  rw [certifiedGlobalCell, hball i]
  exact hasAENormalIndicatorTrace_disjointifiedBall center radius i

end
end VPSP.N2AffineBallDisjointificationTrace20260927

#print axioms VPSP.N2AffineBallDisjointificationTrace20260927.finite_horizontal_disjointifiedBall_frontier_trace
#print axioms VPSP.N2AffineBallDisjointificationTrace20260927.sameCenter_ball_inter_eq_ball_min
#print axioms VPSP.N2AffineBallDisjointificationTrace20260927.hasAENormalIndicatorTrace_disjointifiedBall
#print axioms VPSP.N2AffineBallDisjointificationTrace20260927.tendsto_certifiedCell_of_ballParent_provenance
