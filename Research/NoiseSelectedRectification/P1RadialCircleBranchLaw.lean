import Research.NoiseSelectedRectification.P1CountablePosteriorLaw
import Research.NoiseSelectedRectification.RadialTwistMidpointCircleSeriesTannery
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus

/-!
# A concrete noncompact radial branch-law limit

This module instantiates the countable law theorem on the positive tail of
actual midpoint-caustic circles.  Its envelope is not a supplied coefficient
series: the imported radial analysis derives it from the circle radii, the
Gaussian source factor retained on a physical tube, and the normal-profile
estimate.  The statement concerns the normalized *tube branch* law.  A
separate complement theorem is still required before it can be identified
with the full two-dimensional posterior law.
-/

namespace VPSP.P1RadialCircleBranchLaw

open Filter Topology MeasureTheory Set
open VPSP.CountableStratifiedGaussianPosteriorSelection
open VPSP.P1CountablePosteriorLaw
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleAngularLift
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistPosteriorSpatialModulus
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- The exact full-normal, full-angle coefficient of the `n`-th positive
midpoint caustic circle at twist strength `π`. -/
def positiveCircleCoefficient (n : ℕ) : ℝ :=
  oneCircleFullTubeCoefficient Real.pi
    (Real.sqrt (positiveCausticRadiusSq Real.pi n))

/-- The actual positive-noise physical-tube contribution of the `n`-th
circle. -/
def positiveCircleContribution (epsilon : ℝ) (n : ℕ) : ℝ :=
  positiveCirclePhysicalTubeContribution Real.pi Real.pi_pos n epsilon

theorem positiveCircleCoefficient_pos (n : ℕ) :
    0 < positiveCircleCoefficient n := by
  unfold positiveCircleCoefficient oneCircleFullTubeCoefficient
    oneCircleFullNormalCoefficient
  have hr : 0 < Real.sqrt (positiveCausticRadiusSq Real.pi n) := by
    apply Real.sqrt_pos.2
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  positivity

/-- The summability proof is geometric: the prior's retained factor is
`exp (-r_n^2/8)` and the exact affine phase-radius relation makes that a
geometric tail.  It is not an assumption about the coefficient sequence. -/
theorem positiveCircleCoefficient_summable :
    Summable positiveCircleCoefficient := by
  apply (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).of_norm_bounded
  intro n
  apply le_of_tendsto
    (positiveCirclePhysicalTubeContribution_tendsto Real.pi_pos n).norm
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  simpa [positiveCircleCoefficient, positiveCircleContribution] using
    (norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hepsilon)

/-- The homogeneous codimension label is the correct normalization for the
positive caustic-circle tail: every retained circle has the same normal
codimension, while its geometric coefficient remains circle-dependent. -/
def positiveCircleData : CountableStratifiedData ℕ where
  minimumCodimension := 1
  codimension := fun _ => 1
  coefficient := positiveCircleCoefficient
  minimum_le := fun _ => le_rfl
  minimum_attained := ⟨0, rfl⟩
  coefficient_pos := positiveCircleCoefficient_pos
  leading_summable := by
    simpa using positiveCircleCoefficient_summable

/-- The actual circle-tube contribution has its intrinsic coefficient as the
branchwise small-noise limit. -/
theorem positiveCircleContribution_tendsto (n : ℕ) :
    Tendsto (fun epsilon : ℝ => positiveCircleContribution epsilon n)
      (𝓝[>] (0 : ℝ))
      (𝓝 (tanneryBranchLimit positiveCircleData n)) := by
  simpa [positiveCircleContribution, positiveCircleData, positiveCircleCoefficient,
    tanneryBranchLimit] using
    (positiveCirclePhysicalTubeContribution_tendsto Real.pi_pos n)

/-- The radius-derived full-angle envelope controls all positive circles at
once for sufficiently small positive noise. -/
theorem eventually_positiveCircleContribution_domination :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ n,
      ‖positiveCircleContribution epsilon n‖ ≤
        physicalCircleFullPhaseMajorant Real.pi (n : ℤ) := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with epsilon hepsilon
  intro n
  simpa [positiveCircleContribution] using
    (norm_positiveCirclePhysicalTubeContribution_le Real.pi_pos n hepsilon)

/-- The rescaled one-circle likelihood is nonnegative at positive refresh.
This elementary sign fact is kept explicit because the branch-law conclusion
must be about probabilities, not merely normalized signed amplitudes. -/
theorem rescaledOneCircleLikelihoodIntegrand_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (r phi u : ℝ) :
    0 ≤ rescaledOneCircleLikelihoodIntegrand Real.pi r epsilon (phi, u) := by
  unfold rescaledOneCircleLikelihoodIntegrand
  apply mul_nonneg
  · apply mul_nonneg
    · exact sq_nonneg epsilon
    · exact additiveGaussianKernelReal_nonneg
        (ouPosteriorVariance_pos (sq_pos_of_pos hepsilon) (by norm_num)) _ _
  · unfold sourceGaussianTubeFactor
    positivity

/-- Every actual positive-circle tube contribution is nonnegative at positive
refresh.  The proof descends to the physical normal indicator, so it does not
infer positivity from an asymptotic coefficient. -/
theorem positiveCircleContribution_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (n : ℕ) :
    0 ≤ positiveCircleContribution epsilon n := by
  unfold positiveCircleContribution positiveCirclePhysicalTubeContribution
    fullAngularPhysicalTubeContribution
  apply integral_nonneg_of_ae
  filter_upwards with phi
  unfold physicalTubeNormalContribution
  apply integral_nonneg_of_ae
  filter_upwards with u
  unfold physicalTubeNormalIntegrand
  by_cases hu : u ∈ physicalRescaledNormalSet
      (positiveCircleTubeWidth Real.pi Real.pi_pos n) epsilon
  · rw [Set.indicator_of_mem hu]
    exact rescaledOneCircleLikelihoodIntegrand_nonneg hepsilon _ phi u
  · rw [Set.indicator_of_notMem hu]
    exact le_rfl

/-- The concrete positive-circle weights are eventually genuine probability
masses.  Their denominator lower bound is derived from the radius-based
summable envelope and positive leading mixture, not assumed separately. -/
theorem eventually_positiveCirclePosterior_isProbability :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∀ n, 0 ≤ posteriorWeight positiveCircleContribution epsilon n) ∧
      (∑' n, posteriorWeight positiveCircleContribution epsilon n) = 1 := by
  have htotal : Tendsto (fun epsilon : ℝ => ∑' n,
      positiveCircleContribution epsilon n) (𝓝[>] (0 : ℝ))
      (𝓝 (leadingCoefficient positiveCircleData)) := by
    simpa [positiveCircleData, leadingCoefficient, tanneryBranchLimit,
      positiveCircleCoefficient] using
      (tendsto_tsum_of_dominated_convergence
        (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos)
        positiveCircleContribution_tendsto
        eventually_positiveCircleContribution_domination)
  have hleading : 0 < leadingCoefficient positiveCircleData :=
    leadingCoefficient_pos positiveCircleData
  have hden : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < ∑' n, positiveCircleContribution epsilon n :=
    (tendsto_order.mp htotal).1 _ (by linarith)
  filter_upwards [hden, self_mem_nhdsWithin] with epsilon hdenominator hepsilon
  constructor
  · intro n
    unfold posteriorWeight
    exact div_nonneg (positiveCircleContribution_nonneg hepsilon n)
      hdenominator.le
  · rw [show (fun n => posteriorWeight positiveCircleContribution epsilon n) =
      fun n => positiveCircleContribution epsilon n /
        ∑' j, positiveCircleContribution epsilon j by rfl]
    rw [tsum_div_const]
    exact div_self (ne_of_gt hdenominator)

/-- **Concrete branch-law theorem.**  The normalized positive caustic-circle
tube weights converge in total variation to their exact Gaussian geometric
mixture.  This is a law statement over the genuinely infinite physical
circle tail, not merely convergence of its normalizing series. -/
theorem positiveCirclePosterior_totalVariation_tendsto :
    Tendsto
      (fun epsilon : ℝ => branchTotalVariation
        (posteriorWeight positiveCircleContribution epsilon)
        (selectedWeight positiveCircleData))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply posteriorWeight_totalVariation_tendsto_zero_of_tannery
    positiveCircleData positiveCircleContribution
    (fun n => physicalCircleFullPhaseMajorant Real.pi (n : ℤ))
  · exact summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos
  · exact positiveCircleContribution_tendsto
  · exact eventually_positiveCircleContribution_domination

/-- **Observable form of the concrete branch law.**  Every bounded observable
of the actual positive caustic-circle label has convergent posterior
expectation.  In particular this covers every bounded-Lipschitz observable on
the discrete circle-index space.  This is deliberately a statement about the
physical tube branch law only: extending it to bounded-Lipschitz functions on
the ambient plane requires a separate within-tube and complement argument. -/
theorem positiveCirclePosterior_centeredObservable_tendsto_zero
    (observable : ℕ → ℝ) (bound : ℝ)
    (observable_bound : ∀ n, ‖observable n‖ ≤ bound) :
    Tendsto
      (fun epsilon : ℝ => ∑' n,
        (posteriorWeight positiveCircleContribution epsilon n -
          selectedWeight positiveCircleData n) * observable n)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply boundedObservableDifference_tendsto_zero_of_dominated
    (posteriorWeight positiveCircleContribution)
    (selectedWeight positiveCircleData)
    (fun n => (3 / leadingCoefficient positiveCircleData) *
      physicalCircleFullPhaseMajorant Real.pi (n : ℤ))
    observable bound observable_bound
  · exact (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos).mul_left _
  · intro n
    exact posteriorWeight_tendsto_selectedWeight_of_tannery
      positiveCircleData positiveCircleContribution
      (fun n => physicalCircleFullPhaseMajorant Real.pi (n : ℤ))
      (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos)
      (by simpa [tanneryBranchLimit] using positiveCircleContribution_tendsto)
      eventually_positiveCircleContribution_domination n
  · simpa using posteriorWeight_domination_of_tannery
      positiveCircleData positiveCircleContribution
      (fun n => physicalCircleFullPhaseMajorant Real.pi (n : ℤ))
      (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos)
      (by simpa [tanneryBranchLimit] using positiveCircleContribution_tendsto)
      eventually_positiveCircleContribution_domination

end

end VPSP.P1RadialCircleBranchLaw

#print axioms VPSP.P1RadialCircleBranchLaw.positiveCircleCoefficient_summable
#print axioms VPSP.P1RadialCircleBranchLaw.eventually_positiveCirclePosterior_isProbability
#print axioms VPSP.P1RadialCircleBranchLaw.positiveCirclePosterior_totalVariation_tendsto
#print axioms VPSP.P1RadialCircleBranchLaw.positiveCirclePosterior_centeredObservable_tendsto_zero
