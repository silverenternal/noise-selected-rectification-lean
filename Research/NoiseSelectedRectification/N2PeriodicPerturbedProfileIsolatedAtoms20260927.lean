import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927

/-! A transverse non-sine periodic perturbation.  This file establishes the
isolated-cell analytic atoms; it does not assert a full-evidence expansion. -/

namespace VPSP.N2PeriodicPerturbedProfileIsolatedAtoms20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1TwoNormalGaussianMass
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- The periodic profile is `sin(πt) + sin(πt)^3`, rather than a rescaled sine. -/
def perturbedPeriodicProfile (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) * (1 + Real.sin (Real.pi * t) ^ 2)

theorem perturbedPeriodicProfile_sq_ge_sine_sq (t : ℝ) :
    Real.sin (Real.pi * t) ^ 2 ≤ perturbedPeriodicProfile t ^ 2 := by
  unfold perturbedPeriodicProfile
  have h : 0 ≤ Real.sin (Real.pi * t) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (Real.sin (Real.pi * t) ^ 2)]

/-- At a rescaled integer root, the extra cubic term disappears in the limit. -/
def perturbedScaledRawKernel (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(((n : ℝ) + epsilon * p.1) ^ 2 + (1 + epsilon * p.2) ^ 2) / 2) *
    Real.exp (-((1 + epsilon * p.2) ^ 2 *
      (((Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) *
        (1 + Real.sin (Real.pi * (epsilon * p.1)) ^ 2)) ^ 2 + p.2 ^ 2)) / 2)

def perturbedScaledDensity (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (isolatedScaledWindow epsilon).indicator (perturbedScaledRawKernel n epsilon) p

theorem perturbedScaledRawKernel_zero (n : ℤ) (p : ℝ × ℝ) :
    perturbedScaledRawKernel n 0 p = isolatedScaledLimitKernel n p := by
  simp [perturbedScaledRawKernel, isolatedScaledLimitKernel]

theorem perturbedScaledRawKernel_tendsto (n : ℤ) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => perturbedScaledRawKernel n epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedScaledLimitKernel n p)) := by
  rw [← perturbedScaledRawKernel_zero]
  have h : Continuous (fun epsilon : ℝ => perturbedScaledRawKernel n epsilon p) := by
    unfold perturbedScaledRawKernel
    fun_prop
  exact h.continuousAt.tendsto.mono_left inf_le_left

theorem perturbedScaledDensity_tendsto (n : ℤ) (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => perturbedScaledDensity n epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedScaledLimitKernel n p)) := by
  have hfun : (fun epsilon : ℝ => perturbedScaledDensity n epsilon p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => perturbedScaledRawKernel n epsilon p) := by
    filter_upwards [isolatedScaledWindow_eventually p] with epsilon hp
    simp [perturbedScaledDensity, Set.indicator_of_mem hp]
  exact (perturbedScaledRawKernel_tendsto n p).congr' hfun.symm

theorem perturbedScaledRawKernel_le_sine (n : ℤ) (epsilon : ℝ) (p : ℝ × ℝ) :
    perturbedScaledRawKernel n epsilon p ≤ isolatedScaledRawKernel n epsilon p := by
  unfold perturbedScaledRawKernel isolatedScaledRawKernel
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ (Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) ^ 2 :=
    sq_nonneg _
  have hfactor : 0 ≤ Real.sin (Real.pi * (epsilon * p.1)) ^ 2 := sq_nonneg _
  have hlarge :
      (Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) ^ 2 ≤
      ((Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) *
        (1 + Real.sin (Real.pi * (epsilon * p.1)) ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * (epsilon * p.1)) ^ 2)]
  nlinarith [sq_nonneg (1 + epsilon * p.2)]

theorem perturbedScaledDensity_le_majorant (i : ℕ) {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedScaledDensity (periodicIsolatedIndex i) epsilon p ≤
      isolatedScaledMajorant i p := by
  by_cases hp : p ∈ isolatedScaledWindow epsilon
  · simpa [perturbedScaledDensity, Set.indicator_of_mem hp] using
      (perturbedScaledRawKernel_le_sine (periodicIsolatedIndex i) epsilon p).trans
        (isolatedScaledRawKernel_le_majorant i hepsilon hp)
  · rw [perturbedScaledDensity, Set.indicator_of_notMem hp]
    unfold isolatedScaledMajorant periodicIsolatedGaussianBudget twoNormalGaussianProfile
    positivity

theorem perturbedScaledDensity_integral_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, perturbedScaledDensity (periodicIsolatedIndex i) epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume)) := by
  apply tendsto_integral_filter_of_dominated_convergence (isolatedScaledMajorant i)
  · filter_upwards with epsilon
    unfold perturbedScaledDensity
    have hcont : Continuous (perturbedScaledRawKernel (periodicIsolatedIndex i) epsilon) := by
      unfold perturbedScaledRawKernel
      fun_prop
    exact hcont.aestronglyMeasurable.indicator (measurableSet_isolatedScaledWindow epsilon)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact perturbedScaledDensity_le_majorant i (ne_of_gt hepsilon) p
    · unfold perturbedScaledDensity perturbedScaledRawKernel
      by_cases hp : p ∈ isolatedScaledWindow epsilon
      · rw [Set.indicator_of_mem hp]
        exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      · rw [Set.indicator_of_notMem hp]
  · exact integrable_isolatedScaledMajorant i
  · exact Filter.Eventually.of_forall fun p => perturbedScaledDensity_tendsto _ p

/-- The local second-order coefficient is unchanged by the cubic perturbation. -/
def perturbedNormalizedIsolatedMass (epsilon : ℝ) (i : ℕ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, perturbedScaledDensity (periodicIsolatedIndex i) epsilon p ∂volume

theorem perturbedNormalizedIsolatedMass_tendsto (i : ℕ) :
    Tendsto (fun epsilon : ℝ => perturbedNormalizedIsolatedMass epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (isolatedSecondOrderCoefficient i)) := by
  have h := (perturbedScaledDensity_integral_tendsto i).const_mul
    (standardGaussianNormalizingConstant 2)
  have hcoeff : standardGaussianNormalizingConstant 2 *
      (∫ p : ℝ × ℝ, isolatedScaledLimitKernel (periodicIsolatedIndex i) p ∂volume) =
      isolatedSecondOrderCoefficient i := by
    rw [integral_isolatedScaledLimitKernel]
    unfold isolatedSecondOrderCoefficient standardGaussianNormalizingConstant
    norm_num
    field_simp [Real.pi_ne_zero]
  simpa [perturbedNormalizedIsolatedMass, hcoeff] using h

theorem perturbedNormalizedIsolatedMass_nonneg (epsilon : ℝ) (i : ℕ) :
    0 ≤ perturbedNormalizedIsolatedMass epsilon i := by
  unfold perturbedNormalizedIsolatedMass
  apply mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
  apply integral_nonneg
  intro p
  unfold perturbedScaledDensity perturbedScaledRawKernel
  by_cases hp : p ∈ isolatedScaledWindow epsilon
  · rw [Set.indicator_of_mem hp]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  · simp [Set.indicator_of_notMem hp]

theorem perturbedNormalizedIsolatedMass_le_majorant {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (i : ℕ) :
    perturbedNormalizedIsolatedMass epsilon i ≤ isolatedAggregateMajorant i := by
  have hbound :
      (∫ p : ℝ × ℝ, perturbedScaledDensity (periodicIsolatedIndex i) epsilon p ∂volume) ≤
      ∫ p : ℝ × ℝ, isolatedScaledMajorant i p ∂volume := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun p => by
        unfold perturbedScaledDensity perturbedScaledRawKernel
        by_cases hp : p ∈ isolatedScaledWindow epsilon
        · rw [Set.indicator_of_mem hp]
          exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
        · simp [Set.indicator_of_notMem hp]
    · exact integrable_isolatedScaledMajorant i
    · exact Filter.Eventually.of_forall fun p =>
        perturbedScaledDensity_le_majorant i hepsilon p
  unfold perturbedNormalizedIsolatedMass isolatedAggregateMajorant
  have hnorm : 0 ≤ standardGaussianNormalizingConstant 2 :=
    (standardGaussianNormalizingConstant_pos 2).le
  have hmul := mul_le_mul_of_nonneg_left hbound hnorm
  refine le_trans hmul ?_
  unfold isolatedScaledMajorant
  rw [integral_const_mul, integral_twoNormalGaussianProfile]
  norm_num
  have hroot : Real.sqrt Real.pi * Real.sqrt 2 *
      (Real.sqrt Real.pi * Real.sqrt 8) = 4 * Real.pi := by
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
      nlinarith [Real.sq_sqrt Real.pi_nonneg]
    have h28 : Real.sqrt (2 : ℝ) * Real.sqrt 8 = 4 := by
      rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    calc
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          (Real.sqrt 2 * Real.sqrt 8) := by ring
      _ = 4 * Real.pi := by rw [hpi, h28]; ring
  rw [hroot]
  apply le_of_eq
  ring

/-- Countably many perturbed isolated roots retain the explicit sine-model
second-order coefficient, with a summable bound uniform in noise. -/
theorem perturbedNormalizedIsolatedMass_tsum_tendsto :
    Tendsto (fun epsilon : ℝ => ∑' i : ℕ, perturbedNormalizedIsolatedMass epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
  unfold isolatedSecondOrderTotalCoefficient
  apply tendsto_tsum_of_dominated_convergence summable_isolatedAggregateMajorant
    perturbedNormalizedIsolatedMass_tendsto
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (perturbedNormalizedIsolatedMass_nonneg epsilon i)]
  exact perturbedNormalizedIsolatedMass_le_majorant (ne_of_gt hepsilon) i

#print axioms perturbedScaledDensity_integral_tendsto
#print axioms perturbedNormalizedIsolatedMass_tsum_tendsto

end
end VPSP.N2PeriodicPerturbedProfileIsolatedAtoms20260927
