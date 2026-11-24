import Research.NoiseSelectedRectification.N2FlatBallOneTimeIncidenceCharge20260927
import Research.NoiseSelectedRectification.N2RestrictedSublevelGaussianTail20260926

/-! An unconditional (within the explicit flat ball-source subclass)
Gaussian-normalized selected physical tail. Only raw zero-line coverage is
assumed; matching-scale localization and one-time incidence charge are
proved by the imported F-side ball geometry. -/

namespace VPSP.N2FlatBallGaussianSelectedTail20260927

open Set MeasureTheory ProbabilityTheory Filter Topology
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1EnergyGapComplement
open VPSP.N2FlatBallIncidenceLocalization20260927
open VPSP.N2FlatBallOneTimeIncidenceCharge20260927
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2RestrictedSublevelGaussianTail20260926

noncomputable section

/-- True Gaussian prior and residual likelihood on the actual least-index
cells of every zero-line-covering flat ball-source family. No charge or
matching-scale localization is an extra hypothesis. -/
theorem exists_eventual_flatBall_standardGaussian_selectedTail
    (center radius : ℕ → ℝ)
    (hcover : ∀ s : ℝ, ((0 : ℝ), s) ∈ ⋃ n, flatBallSource center radius n)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in allocatedTail (flatBallCell center radius) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) / epsilon < eta := by
  let mu : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  haveI : IsProbabilityMeasure mu := inferInstance
  let c : ℝ := eta / (2 * powerShellConstant 1)
  have hpShell : 0 < powerShellConstant 1 := powerShellConstant_pos 1
  have hc : 0 < c := div_pos heta (by positivity)
  obtain ⟨N, δ, hδ, hcharge⟩ :=
    exists_initial_flatBall_incidenceTube_standardGaussian_le_small_rankOne
      center radius hcover hc
  have hrho : Measurable (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  have hcell : ∀ n, MeasurableSet (flatBallCell center radius n) := by
    intro n
    exact measurableSet_disjointifyCover (flatBallSource center radius)
      (fun k => Metric.isOpen_ball.measurableSet) n
  have htail : MeasurableSet (allocatedTail (flatBallCell center radius) N) :=
    measurableSet_allocatedTail _ hcell N
  have hsub : ∀ t : ℝ, 0 < t → t ≤ (δ / 2) / 2 →
      mu.real (allocatedTail (flatBallCell center radius) N ∩
        {p | |p.1| ≤ t}) ≤ c * t := by
    intro t ht htdelta
    have hsmall : 2 * t < δ := by linarith
    have hmono := measureReal_mono
      (flatBallTail_sublevel_subset_incidenceTube center radius N ht)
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
    (allocatedTail (flatBallCell center radius) N) htail
    (half_pos hδ) 1 (by simpa only [pow_one] using hsub) hepsilon
  have hdiv := div_le_div_of_nonneg_right hbound hepsilon.le
  have hcEq : powerShellConstant 1 * c = eta / 2 := by
    dsimp [c]
    field_simp [ne_of_gt (powerShellConstant_pos 1)]
  change (∫ p in allocatedTail (flatBallCell center radius) N,
      gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon < eta
  calc
    (∫ p in allocatedTail (flatBallCell center radius) N,
        gaussianLikelihood (fun p : ℝ × ℝ => |p.1|) epsilon p ∂mu) / epsilon ≤
        (powerShellConstant 1 * c * epsilon +
          Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2))) / epsilon := by
      simpa only [pow_one] using hdiv
    _ = eta / 2 +
        Real.exp (-((δ / 2) / 2) ^ 2 / (2 * epsilon ^ 2)) / epsilon := by
      rw [add_div, mul_div_cancel_right₀ _ hepsilon.ne', hcEq]
    _ < eta := by linarith

end
end VPSP.N2FlatBallGaussianSelectedTail20260927

#print axioms VPSP.N2FlatBallGaussianSelectedTail20260927.exists_eventual_flatBall_standardGaussian_selectedTail
