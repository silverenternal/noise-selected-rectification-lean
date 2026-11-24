import Research.NoiseSelectedRectification.P2SublevelEvidencePowerLaw

namespace VPSP.R2SublevelEvidenceLowerPower

open Filter Topology MeasureTheory Set
open VPSP.P2SublevelEvidencePowerLaw

noncomputable section

variable {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
  (rho : Omega -> Real)

/-- A lower bound for the residual sublevel mass at scale `a * epsilon`
transfers to the actual Gaussian evidence with its exact Gaussian loss. -/
theorem sublevel_mass_mul_gaussian_scale_le_evidence
    (hrho : Measurable rho) (hnonneg : forall x, 0 <= rho x)
    {epsilon a : Real} (hepsilon : 0 < epsilon) (ha : 0 <= a) :
    sublevelMass mu rho (a * epsilon) * Real.exp (-a ^ 2 / 2) <=
      gaussianEvidence mu rho epsilon := by
  have h := sublevelMass_mul_gaussian_le_evidence mu rho hrho hnonneg hepsilon
    (mul_nonneg ha hepsilon.le)
  have hexponent : -(a * epsilon) ^ 2 / (2 * epsilon ^ 2) = -a ^ 2 / 2 := by
    field_simp [hepsilon.ne']
  simpa only [hexponent] using h

/-- A scale-local lower power law for sublevel mass gives the corresponding
lower power law for the true Gaussian evidence. -/
theorem evidence_lower_of_sublevel_lower_power
    (hrho : Measurable rho) (hnonneg : forall x, 0 <= rho x)
    {epsilon a c : Real} {q : Nat} (hepsilon : 0 < epsilon) (ha : 0 <= a)
    (hlower : c * epsilon ^ q <= sublevelMass mu rho (a * epsilon)) :
    (Real.exp (-a ^ 2 / 2) * c) * epsilon ^ q <=
      gaussianEvidence mu rho epsilon := by
  calc
    (Real.exp (-a ^ 2 / 2) * c) * epsilon ^ q =
        (c * epsilon ^ q) * Real.exp (-a ^ 2 / 2) := by ring
    _ <= sublevelMass mu rho (a * epsilon) * Real.exp (-a ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hlower (Real.exp_nonneg _)
    _ <= gaussianEvidence mu rho epsilon :=
      sublevel_mass_mul_gaussian_scale_le_evidence mu rho hrho hnonneg hepsilon ha

/-- The lower power transfer is stable under the punctured small-noise filter. -/
theorem eventually_evidence_lower_of_eventually_sublevel_lower_power
    (hrho : Measurable rho) (hnonneg : forall x, 0 <= rho x)
    {a c : Real} {q : Nat} (ha : 0 <= a)
    (hlower : ∀ᶠ epsilon : Real in 𝓝[>] (0 : Real),
      c * epsilon ^ q <= sublevelMass mu rho (a * epsilon)) :
    ∀ᶠ epsilon : Real in 𝓝[>] (0 : Real),
      (Real.exp (-a ^ 2 / 2) * c) * epsilon ^ q <= gaussianEvidence mu rho epsilon := by
  filter_upwards [self_mem_nhdsWithin, hlower] with epsilon hepsilon hlower
  exact evidence_lower_of_sublevel_lower_power mu rho hrho hnonneg hepsilon ha hlower

/-- Combining a lower sublevel power law at one noise scale with a local
upper sublevel power law gives a finite-noise sandwich for Gaussian evidence.
The exterior exponential remains explicit. -/
theorem evidence_sandwich_of_sublevel_power_laws
    (hrho : Measurable rho) (hnonneg : forall x, 0 <= rho x)
    {epsilon delta a c C : Real} {q : Nat} (hepsilon : 0 < epsilon)
    (ha : 0 <= a) (hdelta : 0 < delta)
    (hlower : c * epsilon ^ q <= sublevelMass mu rho (a * epsilon))
    (hupper : forall t : Real, 0 < t -> t <= delta ->
      sublevelMass mu rho t <= C * t ^ q) :
    (Real.exp (-a ^ 2 / 2) * c) * epsilon ^ q <= gaussianEvidence mu rho epsilon /\
      gaussianEvidence mu rho epsilon <= powerShellConstant q * C * epsilon ^ q +
        Real.exp (-delta ^ 2 / (2 * epsilon ^ 2)) := by
  constructor
  · exact evidence_lower_of_sublevel_lower_power mu rho hrho hnonneg hepsilon ha hlower
  · exact evidence_le_power_add_exponential mu rho hrho hnonneg hdelta q hupper hepsilon

end
end VPSP.R2SublevelEvidenceLowerPower

#print axioms VPSP.R2SublevelEvidenceLowerPower.sublevel_mass_mul_gaussian_scale_le_evidence
#print axioms VPSP.R2SublevelEvidenceLowerPower.evidence_lower_of_sublevel_lower_power
#print axioms VPSP.R2SublevelEvidenceLowerPower.eventually_evidence_lower_of_eventually_sublevel_lower_power
#print axioms VPSP.R2SublevelEvidenceLowerPower.evidence_sandwich_of_sublevel_power_laws
