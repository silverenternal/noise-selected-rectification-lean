import Research.NoiseSelectedRectification.N2AffineZeroCoverCanonicalAllocation20260927
import Research.NoiseSelectedRectification.N2FlatBallOneTimeIncidenceCharge20260927
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! Standard-Gaussian finite-head tail for the independent canonical
zero-fibre source allocation. No near-level nonescape premise. -/

namespace VPSP.N2AffineZeroCoverGaussianTail20260927

open Set Metric MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2AffineZeroCoverCanonicalAllocation20260927
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2DisjointifyFiniteSourceHead20260926
open VPSP.N2FlatBallOneTimeIncidenceCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926
open VPSP.P2SublevelEvidencePowerLaw VPSP.P1EnergyGapComplement

noncomputable section

/-- Every compact zero-line core has a uniform normal tube in an initial head
of the independent original-source least-index allocation. -/
theorem exists_initial_zeroCoverCell_head_uniform_normal_tube
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball (0 : ℝ) δ ×ˢ K ⊆
        ⋃ n ∈ Finset.range N, affineZeroCoverCell n := by
  have hcore : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ ⋃ n, affineZeroCoverSource n := by
    intro p hp
    exact affineZeroCover_zeroLine_covered ⟨hp.1, trivial⟩
  obtain ⟨head, δ, hδ, htube⟩ := exists_finite_head_uniform_normal_tube
    affineZeroCoverSource isOpen_affineZeroCoverSource K hK 0 hcore
  refine ⟨head.sup id + 1, δ, hδ, ?_⟩
  intro p hp
  have hraw := htube hp
  have hselected := finite_source_head_subset_selected_prefix
    affineZeroCoverSource head hraw
  simpa only [affineZeroCoverCell_eq_disjointify] using hselected

/-- A later zero-cover cell with small normal coordinate must have tangent
coordinate outside the compact core owned by its initial head. -/
theorem exists_initial_zeroCover_tail_sublevel_subset_strip_tangentTail
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t} ⊆
          Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ := by
  obtain ⟨N, δ, hδ, howned⟩ :=
    exists_initial_zeroCoverCell_head_uniform_normal_tube K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta p hp
  have havoid := later_disjoint_cells_avoid_initial_tube
    affineZeroCoverCell pairwiseDisjoint_affineZeroCoverCell N
      (Metric.ball (0 : ℝ) δ ×ˢ K) howned hp.1
  have hnormal : p.1 ∈ Metric.ball (0 : ℝ) (2 * t) := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      (lt_of_le_of_lt hp.2 (by linarith : t < 2 * t))
  refine ⟨hnormal, ?_⟩
  intro hKp
  apply havoid
  exact ⟨Metric.ball_subset_ball (le_of_lt htdelta) hnormal, hKp⟩

/-- A single Gaussian normal strip and a single tangent Gaussian complement
charge the entire independent selected tail sublevel union. -/
theorem exists_initial_zeroCover_sublevel_gaussian_le_tangentTail
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t}) ≤
            (gaussianPDFReal 0 1 0 * (4 * t)) *
              (gaussianReal 0 1).real Kᶜ := by
  obtain ⟨N, δ, hδ, hsubset⟩ :=
    exists_initial_zeroCover_tail_sublevel_subset_strip_tangentTail K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have hbound : ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t}) ≤
      (gaussianReal 0 1) (Metric.ball (0 : ℝ) (2 * t)) *
        (gaussianReal 0 1) Kᶜ := by
    calc
      _ ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (Metric.ball (0 : ℝ) (2 * t) ×ˢ Kᶜ) := measure_mono (hsubset t ht htdelta)
      _ = _ := by rw [Measure.prod_prod]
  have hnormal := standardGaussian_normalBall_le_four_pdf0_t ht
  have hmass : ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t}) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 0 * (4 * t)) *
        (gaussianReal 0 1) Kᶜ :=
    hbound.trans (mul_le_mul_left hnormal _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (gaussianReal 0 1) _)) hmass
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg 0 1 0)
      (by positivity : 0 ≤ 4 * t))] using hreal

/-- Gaussian tightness makes the one-time rank-one coefficient arbitrarily
small after a finite selected head. -/
theorem exists_initial_zeroCover_sublevel_gaussian_le_small_rankOne
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → 2 * t < δ →
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t}) ≤
            eta * t := by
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
    exists_initial_zeroCover_sublevel_gaussian_le_tangentTail K hK
  refine ⟨N, δ, hδ, ?_⟩
  intro t ht htdelta
  have h := hbound t ht htdelta
  have hmul : (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ ≤
      (M * (4 * t)) * θ :=
    mul_le_mul_of_nonneg_left hreal (mul_nonneg hM (by positivity))
  calc
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        (allocatedTail affineZeroCoverCell N ∩ {p : ℝ × ℝ | |p.1| ≤ t}) ≤
          (M * (4 * t)) * (gaussianReal 0 1).real Kᶜ := h
    _ ≤ (M * (4 * t)) * θ := hmul
    _ = (M * 4 * θ) * t := by ring
    _ ≤ eta * t := mul_le_mul_of_nonneg_right hcoef ht.le

/-- True Gaussian prior and residual likelihood on the independent least-index
cells of the original affine zero-fibre canonical Euclidean-disk sources.
No near-level nonescape witness is assumed. -/
theorem exists_eventual_zeroCover_standardGaussian_selectedTail
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (affineZeroCoverCell) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  let mu : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure mu := inferInstance
  let c : ℝ := eta / (2 * powerShellConstant 1)
  have hpShell : 0 < powerShellConstant 1 := powerShellConstant_pos 1
  have hc : 0 < c := div_pos heta (by positivity)
  obtain ⟨N, δ, hδ, hcharge⟩ :=
    exists_initial_zeroCover_sublevel_gaussian_le_small_rankOne hc
  have hrho : Measurable (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  have hcell : ∀ n, MeasurableSet (affineZeroCoverCell n) := by
    intro n
    exact measurableSet_affineZeroCoverCell n
  have htail : MeasurableSet (allocatedTail (affineZeroCoverCell) N) :=
    measurableSet_allocatedTail _ hcell N
  have hsub : ∀ t : ℝ, 0 < t → t ≤ (δ / 2) / 2 →
      mu.real (allocatedTail (affineZeroCoverCell) N ∩
        {p | |p.1| ≤ t}) ≤ c * t := by
    intro t ht htdelta
    have hsmall : 2 * t < δ := by linarith
    exact hcharge t ht hsmall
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
    (allocatedTail (affineZeroCoverCell) N) htail
    (half_pos hδ) 1 (by simpa only [pow_one] using hsub) hepsilon
  have hdiv := div_le_div_of_nonneg_right hbound hepsilon.le
  have hcEq : powerShellConstant 1 * c = eta / 2 := by
    dsimp [c]
    field_simp [ne_of_gt (powerShellConstant_pos 1)]
  change (∫ p in allocatedTail (affineZeroCoverCell) N,
      gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon < eta
  calc
    (∫ p in allocatedTail (affineZeroCoverCell) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon ≤
        (powerShellConstant 1 * c * epsilon +
          Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2))) / epsilon := by
      simpa only [pow_one] using hdiv
    _ = eta / 2 +
        Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon := by
      rw [add_div, mul_div_cancel_right₀ _ hepsilon.ne', hcEq]
    _ < eta := by linarith

end
end VPSP.N2AffineZeroCoverGaussianTail20260927

#print axioms VPSP.N2AffineZeroCoverGaussianTail20260927.exists_initial_zeroCoverCell_head_uniform_normal_tube
#print axioms VPSP.N2AffineZeroCoverGaussianTail20260927.exists_initial_zeroCover_tail_sublevel_subset_strip_tangentTail

#print axioms VPSP.N2AffineZeroCoverGaussianTail20260927.exists_initial_zeroCover_sublevel_gaussian_le_small_rankOne

#print axioms VPSP.N2AffineZeroCoverGaussianTail20260927.exists_eventual_zeroCover_standardGaussian_selectedTail
