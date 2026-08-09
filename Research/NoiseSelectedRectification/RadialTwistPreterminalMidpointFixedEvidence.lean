import Research.NoiseSelectedRectification.RadialTwistPreterminalMidpointTubeBridge
import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticVelocityAssembly

/-!
# Fixed three-way evidence at the midpoint

This node connects the already proved midpoint denominator asymptotic to the
*fixed* preterminal physical allocation.  It states only the total scaled
evidence limit, whose equality to the true posterior denominator is exact.
It does not infer individual regular/caustic/exterior scalar limits from the
sum; those are the remaining N5 analytic obligations.
-/

namespace VPSP.RadialTwistPreterminalMidpointFixedEvidence

open Filter Topology
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistPreterminalThreeWayQuotient
open VPSP.RadialTwistPreterminalPhysicalComponents
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistMidpointCausticVelocityAssembly
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistMidpointCircleSeriesTannery

noncomputable section

/-- The common fixed-partition scalar evidence, with its codimension-one
normalization, is exactly the true midpoint posterior denominator. -/
theorem epsilon_mul_fixedPhysicalScalarSum_eq_posteriorDenominator
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    epsilon *
      (preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular +
        preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic +
          preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior) =
      epsilon * posteriorDenominatorReal Real.pi (epsilon ^ 2) (1 / 2 : ℝ) 0 := by
  rw [posteriorDenominatorReal_eq_preterminalScalarComponents Real.pi_pos
    (sq_pos_of_pos hepsilon) (by norm_num) (0 : ℝ × ℝ)]
  rfl

/-- The actual fixed three-way scalar allocation has the known positive
total scaled evidence limit at the midpoint.  This is the exact normalization
needed by the common-scale posterior quotient gate. -/
theorem epsilon_mul_fixedPhysicalScalarSum_tendsto_existingLimit :
    Tendsto
      (fun epsilon : ℝ => epsilon *
        (preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .regular +
          preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .caustic +
            preterminalScalarPart Real.pi (epsilon ^ 2) (1 / 2 : ℝ) (0 : ℝ × ℝ) .exterior))
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  apply epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact (epsilon_mul_fixedPhysicalScalarSum_eq_posteriorDenominator hepsilon).symm

/-- The limiting total evidence in the preceding theorem is strictly
positive; this is the denominator hypothesis of the common-scale gate. -/
theorem fullPhysicalIntegerPhaseTubeLimit_pi_pos_fixedPhysical :
    0 < fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos :=
  fullPhysicalIntegerPhaseTubeLimit_pi_pos

end

end VPSP.RadialTwistPreterminalMidpointFixedEvidence

#print axioms
  VPSP.RadialTwistPreterminalMidpointFixedEvidence.epsilon_mul_fixedPhysicalScalarSum_eq_posteriorDenominator
#print axioms
  VPSP.RadialTwistPreterminalMidpointFixedEvidence.epsilon_mul_fixedPhysicalScalarSum_tendsto_existingLimit
#print axioms
  VPSP.RadialTwistPreterminalMidpointFixedEvidence.fullPhysicalIntegerPhaseTubeLimit_pi_pos_fixedPhysical
