import Research.NoiseSelectedRectification.N2AffineDiskIncidenceLocalization20260927
import Research.NoiseSelectedRectification.N2FlatBallOneTimeIncidenceCharge20260927

/-! One-time Gaussian charge of the incidence union for the original affine
Euclidean-disk selected allocation. -/

namespace VPSP.N2AffineDiskOneTimeIncidenceCharge20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N2AffineSelectedCompactCoreSourceTube20260926
open VPSP.N2AffineDiskIncidenceLocalization20260927
open VPSP.N2FlatBallOneTimeIncidenceCharge20260927
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2ActualSelectedTailPriorMass20260926

noncomputable section

private theorem affine_priorOwnerZeroTrace_subset_zeroLine
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affinePriorOwnerZeroTrace hnonescape hne n ⊆ {p : ℝ × ℝ | p.1 = 0} := by
  intro p hp
  rcases hp with hp | hp
  · exact hp.2
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    obtain ⟨_, hkcell⟩ := mem_iUnion.mp hk
    exact hkcell.2

/-- The entire incidence union has one common physical location, beyond a
single compact-core selected head. -/
theorem exists_initial_affineDisk_incidenceTube_subset_normalStrip_tangentTail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        affineDiskIncidenceTube hnonescape hne N t ⊆
          Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ := by
  obtain ⟨N, δ, hδ, howned⟩ :=
    exists_initial_affine_selected_head_uniform_normal_tube hnonescape hne K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta p hp
  obtain ⟨n, hn, hpair⟩ := mem_iUnion₂.mp hp
  obtain ⟨hcell, hnear⟩ := hpair
  have htail : p ∈ ⋃ n ≥ N, affineSelectedGlobalCell hnonescape hne n :=
    mem_iUnion₂.mpr ⟨n, hn, hcell⟩
  have hnotTube := later_disjoint_cells_avoid_initial_tube
    (affineSelectedGlobalCell hnonescape hne)
    (pairwiseDisjoint_affineSelectedGlobalCell hnonescape hne)
    N (Metric.ball (0 : ℝ) δ ×ˢ K) howned htail
  obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  have hqzero : q.1 = 0 := affine_priorOwnerZeroTrace_subset_zeroLine hnonescape hne n hq
  have ha : |p.1| < 2 * t := by
    have hcoord : dist p.1 q.1 ≤ dist p q := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [hqzero] at hcoord
    simpa [Real.dist_eq] using lt_of_le_of_lt hcoord hdist
  refine ⟨?_, ?_⟩
  · simpa [Real.dist_eq] using ha
  · intro hKp
    apply hnotTube
    refine ⟨?_, hKp⟩
    have hδp : |p.1| < δ := lt_trans ha htdelta
    simpa [Real.dist_eq] using hδp

/-- One Gaussian normal strip times one tangent tail; no per-cell summation. -/
theorem exists_initial_affineDisk_incidenceTube_gaussianNormal_le_tangentTail
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod ν).real
          (affineDiskIncidenceTube hnonescape hne N t) ≤
            (gaussianPDFReal 0 1 0 * (4 * t)) * ν.real Kᶜ := by
  obtain ⟨N, δ, hδ, hsubset⟩ :=
    exists_initial_affineDisk_incidenceTube_subset_normalStrip_tangentTail
      hnonescape hne K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have hbound : ((gaussianReal 0 1).prod ν)
      (affineDiskIncidenceTube hnonescape hne N t) ≤
      (gaussianReal 0 1) (Metric.ball (0 : ℝ) (2 * t)) * ν Kᶜ := by
    calc
      _ ≤ ((gaussianReal 0 1).prod ν)
        (Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ) := measure_mono (hsubset t ht htdelta)
      _ = _ := by rw [Measure.prod_prod]
  have hnormal := standardGaussian_normalBall_le_four_pdf0_t ht
  have hmass : ((gaussianReal 0 1).prod ν)
      (affineDiskIncidenceTube hnonescape hne N t) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0 * (4 * t)) * ν Kᶜ :=
    hbound.trans (mul_le_mul_left hnormal _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) hmass
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
      (by positivity : 0 ≤ 4 * t))] using hreal

/-- Both physical coordinates carry the standard Gaussian prior. Compact
zero-line Gaussian cores and the verified normal density ceiling give an
arbitrarily small *one-time* rank-one incidence coefficient. -/
theorem exists_initial_affineDisk_incidenceTube_standardGaussian_le_small_rankOne
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (affineDiskIncidenceTube hnonescape hne N t) ≤ eta * t := by
  let M := gaussianPDFReal 0 1 0
  have hM : 0 ≤ M := gaussianPDFReal_nonneg 0 1 0
  let θ := eta / (8 * (M + 1))
  have hden : 0 < 8 * (M + 1) := by positivity
  have hθ : 0 < θ := div_pos heta hden
  have hcoef : M * 4 * θ ≤ eta := by
    have hnum : M * 4 ≤ 8 * (M + 1) := by nlinarith [hM]
    calc
      M * 4 * θ ≤ (8 * (M + 1)) * θ :=
        mul_le_mul_of_nonneg_right hnum hθ.le
      _ = eta := by
        dsimp [θ]
        field_simp [ne_of_gt hden]
  have hsmall : 0 < ENNReal.ofReal θ := ENNReal.ofReal_pos.mpr hθ
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := gaussianReal 0 1))
      (ENNReal.ofReal θ) hsmall
  have hmass : (gaussianReal 0 1) Kᶜ ≤ ENNReal.ofReal θ := by
    simpa using hKmass (gaussianReal 0 1) rfl
  have hreal : (gaussianReal 0 1).real Kᶜ ≤ θ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    simpa [Measure.real, ENNReal.toReal_ofReal hθ.le] using h
  obtain ⟨N, δ, hδ, hbound⟩ :=
    exists_initial_affineDisk_incidenceTube_gaussianNormal_le_tangentTail
      hnonescape hne K hK (gaussianReal 0 1)
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have h := hbound t ht htdelta
  have hmul : (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ ≤
      (M * (4 * t)) * θ :=
    mul_le_mul_of_nonneg_left hreal (mul_nonneg hM (by positivity))
  calc
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        (affineDiskIncidenceTube hnonescape hne N t) ≤
          (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ := h
    _ ≤ (M * (4 * t)) * θ := hmul
    _ = (M * 4 * θ) * t := by ring
    _ ≤ eta * t := mul_le_mul_of_nonneg_right hcoef ht.le

end
end VPSP.N2AffineDiskOneTimeIncidenceCharge20260927

#print axioms VPSP.N2AffineDiskOneTimeIncidenceCharge20260927.exists_initial_affineDisk_incidenceTube_subset_normalStrip_tangentTail
#print axioms VPSP.N2AffineDiskOneTimeIncidenceCharge20260927.exists_initial_affineDisk_incidenceTube_gaussianNormal_le_tangentTail

#print axioms VPSP.N2AffineDiskOneTimeIncidenceCharge20260927.exists_initial_affineDisk_incidenceTube_standardGaussian_le_small_rankOne
