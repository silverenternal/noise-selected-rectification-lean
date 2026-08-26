import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail

/-!
# Explicit F-side nonescape for the periodic NSR-S calibration

The general NSR-S allocation is intentionally built from canonical local COV
sources.  For the periodic calibration there is also an independently derived
physical partition in P1.  This file transports its *literal low-energy
cover* through the Euclidean coordinate equivalence and records it as an
F-side fact.  It does not identify the P1 cells with canonical COV cells and
therefore does not smuggle a second allocation into the generic theorem.

Its role is falsification-sensitive: it proves that the periodic witness has
a genuine residual sublevel cover before any posterior estimate is used.
-/

namespace VPSP.P2NSRSPeriodicExplicitNonescape

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1EnergyGapComplement

noncomputable section

/-- The transported, explicit P1 physical region.  It is a derived set of
the literal periodic residual, not a field of the NSR-S skeleton. -/
def periodicNSRSExplicitPhysicalRegion : Set Plane :=
  {x | planeToPair x ∈ ⋃ i : ℕ, periodicTubeCell 0 i}

/-- The explicit periodic physical region is Borel. -/
theorem measurableSet_periodicNSRSExplicitPhysicalRegion :
    MeasurableSet periodicNSRSExplicitPhysicalRegion := by
  unfold periodicNSRSExplicitPhysicalRegion
  exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).preimage
    continuous_planeToPair.measurable

/-- The exact NSR-S residual sublevel of squared level `1/16` is contained in
the transported physical region.  This is a true finite-dimensional geometric
nonescape statement: its proof is only the calibrated energy identity and the
P1 low-energy theorem, with no posterior normaliser or tail assumption. -/
theorem periodicNSRS_lowEnergy_mem_explicitPhysicalRegion
    (x : Plane)
    (hx : residualEnergy periodicNSRSSkeleton x ≤ (1 / 16 : ℝ)) :
    x ∈ periodicNSRSExplicitPhysicalRegion := by
  unfold periodicNSRSExplicitPhysicalRegion
  have henergy := periodicNSRS_residualEnergy_pairToPlane (planeToPair x)
  rw [pairToPlane_planeToPair] at henergy
  have hlow : periodicMixedEnergy (planeToPair x) ≤ (1 / 16 : ℝ) := by
    rw [← henergy]
    exact hx
  exact lowEnergy_mem_periodicAllocatedTubeUnion (planeToPair x) hlow

/-- The same conclusion in the literal squared-residual form used by the
generic posterior modules. -/
theorem periodicNSRS_residual_sq_lowEnergy_mem_explicitPhysicalRegion
    (x : Plane)
    (hx : ‖periodicNSRSSkeleton.residual x‖ ^ 2 ≤ (1 / 16 : ℝ)) :
    x ∈ periodicNSRSExplicitPhysicalRegion := by
  apply periodicNSRS_lowEnergy_mem_explicitPhysicalRegion x
  simpa [residualEnergy] using hx

/-- The complementary barrier is the exact contrapositive of the certified
low-energy cover.  It is stated in NSR-S residual energy, so later likelihood
arguments do not need to return to P1 product coordinates. -/
theorem one_sixteenth_le_periodicNSRS_residualEnergy_outside_explicitPhysicalRegion
    {x : Plane} (hx : x ∉ periodicNSRSExplicitPhysicalRegion) :
    (1 / 16 : ℝ) ≤ residualEnergy periodicNSRSSkeleton x := by
  by_contra h
  have hlow : residualEnergy periodicNSRSSkeleton x ≤ (1 / 16 : ℝ) :=
    le_of_not_ge h
  exact hx (periodicNSRS_lowEnergy_mem_explicitPhysicalRegion x hlow)

/-- The literal periodic zero fibre lies in the same explicit region.  This
is separated from the generic canonical allocation because it is a realised
positive-witness calibration, not an identification of two tube systems. -/
theorem periodicNSRS_zeroFibre_subset_explicitPhysicalRegion :
    periodicNSRSSkeleton.zeroFibre ⊆ periodicNSRSExplicitPhysicalRegion := by
  intro x hx
  apply periodicNSRS_lowEnergy_mem_explicitPhysicalRegion x
  have hzero : periodicNSRSSkeleton.residual x = 0 := by
    exact hx
  simp [residualEnergy, hzero]

/-- The realised residual barrier gives the Gaussian likelihood suppression
on the same explicit complement.  This is the NSR-S-coordinate version of
the periodic tail input; no posterior quotient is taken here. -/
theorem periodicNSRS_residualGaussianLikelihood_le_on_explicitPhysicalRegion_compl
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : Plane}
    (hx : x ∉ periodicNSRSExplicitPhysicalRegion) :
    residualGaussianLikelihood periodicNSRSSkeleton epsilon x ≤
      Real.exp (-(1 / 16 : ℝ) / (2 * epsilon ^ 2)) := by
  unfold residualGaussianLikelihood
  change Real.exp (-(residualEnergy periodicNSRSSkeleton x) / (2 * epsilon ^ 2)) ≤
    Real.exp (-(1 / 16 : ℝ) / (2 * epsilon ^ 2))
  apply Real.exp_le_exp.mpr
  have hbar := one_sixteenth_le_periodicNSRS_residualEnergy_outside_explicitPhysicalRegion hx
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv : (1 / 16 : ℝ) / (2 * epsilon ^ 2) ≤
      residualEnergy periodicNSRSSkeleton x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right hbar hden.le
  have hneg : -(residualEnergy periodicNSRSSkeleton x / (2 * epsilon ^ 2)) ≤
      -((1 / 16 : ℝ) / (2 * epsilon ^ 2)) :=
    neg_le_neg hdiv
  simpa only [neg_div] using hneg

/-- Under any genuine probability prior, the exact finite-noise likelihood
mass outside the explicit periodic physical region is controlled by the same
energy barrier.  This is a true set-integral statement, not merely a
pointwise proxy; it may therefore be paired with a future evidence floor. -/
theorem setIntegral_periodicNSRS_residualGaussianLikelihood_le_explicit_gap
    (mu : Measure Plane) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in periodicNSRSExplicitPhysicalRegionᶜ,
      residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂mu) ≤
      Real.exp (-(1 / 16 : ℝ) / (2 * epsilon ^ 2)) := by
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  apply setIntegral_energyGapLikelihood_le_gapExponential
  · exact measurable_residualEnergy periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
  · exact residualEnergy_nonneg periodicNSRSSkeleton
  · exact hepsilon
  · exact measurableSet_periodicNSRSExplicitPhysicalRegion.compl
  · intro x hx
    exact one_sixteenth_le_periodicNSRS_residualEnergy_outside_explicitPhysicalRegion hx

/-- The realised explicit complement is super-polynomially negligible at
every finite NSR-S codimension scale.  The proof uses the same physical
region and the same genuine likelihood integral as the preceding bound. -/
theorem rescaled_setIntegral_periodicNSRS_explicitComplement_tendsto_zero
    (mu : Measure Plane) [IsProbabilityMeasure mu] (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in periodicNSRSExplicitPhysicalRegionᶜ,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂mu) /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail := rescaled_energyGap_tail_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 16) q
  apply squeeze_zero'
    (by
      filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      apply div_nonneg
      · apply integral_nonneg_of_ae
        exact ae_restrict_of_ae (ae_of_all mu fun x =>
          (residualGaussianLikelihood_nonneg_le_one periodicNSRSSkeleton hepsilon x).1)
      · exact (pow_pos hepsilon _).le)
    ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  exact div_le_div_of_nonneg_right
    (setIntegral_periodicNSRS_residualGaussianLikelihood_le_explicit_gap mu hepsilon)
    (pow_pos hepsilon _).le

end

end VPSP.P2NSRSPeriodicExplicitNonescape

#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.measurableSet_periodicNSRSExplicitPhysicalRegion
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRS_lowEnergy_mem_explicitPhysicalRegion
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.one_sixteenth_le_periodicNSRS_residualEnergy_outside_explicitPhysicalRegion
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.periodicNSRS_residualGaussianLikelihood_le_on_explicitPhysicalRegion_compl
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.setIntegral_periodicNSRS_residualGaussianLikelihood_le_explicit_gap
#print axioms VPSP.P2NSRSPeriodicExplicitNonescape.rescaled_setIntegral_periodicNSRS_explicitComplement_tendsto_zero
