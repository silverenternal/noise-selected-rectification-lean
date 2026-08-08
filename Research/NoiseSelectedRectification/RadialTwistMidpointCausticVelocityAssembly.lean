import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries
import Research.NoiseSelectedRectification.RadialTwistMidpointPosteriorVelocity

/-!
# Midpoint caustic denominator--velocity assembly

The midpoint caustic denominator has the codimension-one normalization
`epsilon * D_epsilon -> L`.  At the same physical observation, source
reflection makes the *actual full-source* numerator vanish for every positive
refresh level, before taking any limit.  This file assembles those two facts
at the genuine posterior quotient.

Thus no division of asymptotic expansions is needed at this symmetric point:
the denominator is positive at every positive `epsilon`, the normalized
numerator is identically zero, and the posterior velocity is identically zero.
This conclusion is specific to the contracted centre and does not assert a
velocity limit at a displaced observation.
-/

namespace VPSP.RadialTwistMidpointCausticVelocityAssembly

open Filter
open scoped Topology
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointOddNumeratorCancellation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity

noncomputable section

private theorem oneCircleFullTubeCoefficient_pos
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < oneCircleFullTubeCoefficient κ r := by
  unfold oneCircleFullTubeCoefficient oneCircleFullNormalCoefficient
  positivity

private theorem summable_positiveCausticCircleCoefficients :
    Summable (fun n : ℕ => oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (positiveCausticRadiusSq Real.pi n))) := by
  apply (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).of_norm_bounded
  intro n
  apply le_of_tendsto
    (positiveCirclePhysicalTubeContribution_tendsto Real.pi_pos n).norm
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hε

/-- The coefficient selected by the full caustic denominator expansion is
strictly positive.  This is proved from the positive first circle and the
nonnegative remaining physical circles, rather than inferred from positivity
of each prelimit denominator. -/
theorem fullPhysicalIntegerPhaseTubeLimit_pi_pos :
    0 < fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
  have hnegative :
      0 ≤ negativePhysicalTubeLimitTotal Real.pi Real.pi_pos := by
    unfold negativePhysicalTubeLimitTotal
    apply Finset.sum_nonneg
    intro n hn
    have hR : 0 < integerCausticRadiusSq Real.pi n :=
      (mem_negativePhysicalPhaseFinset_iff Real.pi_pos n).mp hn |>.2
    exact (oneCircleFullTubeCoefficient_pos Real.pi_pos (Real.sqrt_pos.2 hR)).le
  have hcoeffNonneg : ∀ n : ℕ,
      0 ≤ oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)) := by
    intro n
    have hR : 0 < positiveCausticRadiusSq Real.pi n := by
      linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
    exact (oneCircleFullTubeCoefficient_pos Real.pi_pos (Real.sqrt_pos.2 hR)).le
  have hzeroR : 0 < positiveCausticRadiusSq Real.pi 0 := by
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos 0]
  have hpositive :
      0 < ∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)) :=
    summable_positiveCausticCircleCoefficients.tsum_pos hcoeffNonneg 0
      (oneCircleFullTubeCoefficient_pos Real.pi_pos (Real.sqrt_pos.2 hzeroR))
  unfold fullPhysicalIntegerPhaseTubeLimit
  exact add_pos_of_nonneg_of_pos hnegative hpositive

/-- The caustic-normalized actual posterior numerator is exactly zero at each
positive scale.  The refresh variance is `epsilon^2`, matching the denominator
scaling theorem. -/
theorem epsilon_smul_midpoint_posteriorNumerator_zero
    {ε : ℝ} (hε : 0 < ε) :
    ε • posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  rw [midpoint_posteriorNumerator_zero (sq_pos_of_pos hε)]
  exact smul_zero ε

/-- Finite-scale caustic selection for the actual posterior: its normalizer is
strictly positive, its full numerator is zero, and consequently its quotient
velocity is zero.  The statement keeps the three facts together so later
uses cannot silently replace the genuine quotient by a zero-denominator
convention. -/
theorem midpoint_caustic_exact_posterior_selection
    {ε : ℝ} (hε : 0 < ε) :
    0 < posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) ∧
      posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 ∧
      posteriorVelocity Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) = 0 := by
  have hc : 0 < ε ^ 2 := sq_pos_of_pos hε
  exact ⟨posteriorDenominatorReal_pos hc (by norm_num) (0 : ℝ × ℝ),
    midpoint_posteriorNumerator_zero hc,
    midpoint_posteriorVelocity_zero hc⟩

/-- The normalized full-source numerator converges to zero.  This is stronger
than a rate estimate: it is eventually the constant zero function. -/
theorem epsilon_smul_midpoint_posteriorNumerator_tendsto_zero :
    Tendsto
      (fun ε : ℝ =>
        ε • posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
  have heq :
      (fun ε : ℝ =>
        ε • posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ))
        =ᶠ[𝓝[>] (0 : ℝ)] (fun _ε : ℝ => (0 : ℝ × ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact epsilon_smul_midpoint_posteriorNumerator_zero hε
  exact tendsto_const_nhds.congr' heq.symm

/-- Joint caustic scaling of the genuine denominator and numerator.  The
first component retains the nontrivial all-circle coefficient, while the
second component vanishes by exact source symmetry. -/
theorem midpoint_caustic_denominator_numerator_joint_limit :
    Tendsto
      (fun ε : ℝ =>
        (ε * posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ),
          ε • posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos,
        (0 : ℝ × ℝ))) := by
  simpa only [nhds_prod_eq] using
    epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit.prodMk
      epsilon_smul_midpoint_posteriorNumerator_tendsto_zero

/-- Exact compatibility between the normalized quotient and normalized
numerator.  At positive scale both sides vanish, but the accompanying
denominator is genuinely positive, so this is not a zero-over-zero convention.
-/
theorem midpoint_scaled_denominator_smul_velocity_eq_scaled_numerator
    {ε : ℝ} (hε : 0 < ε) :
    (ε * posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ)) •
        posteriorVelocity Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) =
      ε • posteriorNumerator Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) := by
  rw [midpoint_posteriorVelocity_zero (sq_pos_of_pos hε),
    midpoint_posteriorNumerator_zero (sq_pos_of_pos hε)]
  simp

/-- Joint denominator scaling and actual posterior-velocity selection at the
midpoint caustic.  The denominator has the nontrivial codimension-one scale,
whereas the quotient selects the zero velocity exactly at every positive
refresh level. -/
theorem midpoint_caustic_denominator_velocity_joint_limit :
    Tendsto
      (fun ε : ℝ =>
        (ε * posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ),
          posteriorVelocity Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos,
        (0 : ℝ × ℝ))) := by
  have hvelocity :
      Tendsto
        (fun ε : ℝ =>
          posteriorVelocity Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    have heq :
        (fun ε : ℝ =>
          posteriorVelocity Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ))
          =ᶠ[𝓝[>] (0 : ℝ)] (fun _ε : ℝ => (0 : ℝ × ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact midpoint_posteriorVelocity_zero (sq_pos_of_pos hε)
    exact tendsto_const_nhds.congr' heq.symm
  simpa only [nhds_prod_eq] using
    epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit.prodMk hvelocity

/-- The true midpoint denominator diverges at the reciprocal caustic scale.
This is the rate consequence of the strictly positive normalized coefficient,
not merely of pointwise positivity of the posterior density. -/
theorem midpoint_posteriorDenominatorReal_tendsto_atTop :
    Tendsto
      (fun ε : ℝ =>
        posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ))
      (𝓝[>] (0 : ℝ)) atTop := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero
  have hproduct :=
    epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit.pos_mul_atTop
      fullPhysicalIntegerPhaseTubeLimit_pi_pos hinv
  apply hproduct.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt (show 0 < ε from hε)
  exact mul_div_cancel_left₀ _ hε0

end

end VPSP.RadialTwistMidpointCausticVelocityAssembly

#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.epsilon_smul_midpoint_posteriorNumerator_zero
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.midpoint_caustic_exact_posterior_selection
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.epsilon_smul_midpoint_posteriorNumerator_tendsto_zero
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.midpoint_caustic_denominator_numerator_joint_limit
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.midpoint_scaled_denominator_smul_velocity_eq_scaled_numerator
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.midpoint_caustic_denominator_velocity_joint_limit
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.fullPhysicalIntegerPhaseTubeLimit_pi_pos
#print axioms VPSP.RadialTwistMidpointCausticVelocityAssembly.midpoint_posteriorDenominatorReal_tendsto_atTop
