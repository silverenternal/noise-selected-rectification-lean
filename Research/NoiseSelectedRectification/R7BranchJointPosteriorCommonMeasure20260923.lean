import Research.NoiseSelectedRectification.R7SquareSignJointLawTransport20260923

/-!
# R7 branch-joint posterior densities on a common physical measure

This module supplies the elementary normalization algebra needed before the
square/sign joint-law transport can be applied.  The physical sample space is
explicitly branch-aware (`Bool × X`) and both the finite-noise posterior and
its candidate are real densities against one *given* measure `μ` on that
space.  It does not construct `μ` from `(x,y)`, prove that the square/sign map
has a particular pushforward, or establish probability normalization of either
raw density.
-/

namespace VPSP.R7BranchJointPosteriorCommonMeasure20260923

open Filter MeasureTheory Set Topology
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923

noncomputable section

/-- A branch-aware physical state retains the two inverse square branches. -/
abbrev BranchPhysicalState (X : Type*) := Bool × X

/-- Normalize a raw real density by a specified positive physical normalizer. -/
def normalizedRawDensity {X : Type*} (raw : BranchPhysicalState X → ℝ)
    (normalizer : ℝ) : BranchPhysicalState X → ℝ :=
  fun z => raw z / normalizer

/-- The finite-noise posterior density in the branch-aware common-measure model. -/
abbrev physicalPosteriorDensity {X : Type*}
    (rawPosterior : BranchPhysicalState X → ℝ) (normalizer : ℝ) :=
  normalizedRawDensity rawPosterior normalizer

/-- A candidate density is normalized against the same physical normalizer.
This common-normalizer formulation is exactly the one compatible with a raw
coordinate-tail error identity. -/
abbrev physicalCandidateDensity {X : Type*}
    (rawCandidate : BranchPhysicalState X → ℝ) (normalizer : ℝ) :=
  normalizedRawDensity rawCandidate normalizer

/-- Pointwise common-normalizer cancellation. -/
theorem norm_normalizedRawDensity_sub
    {X : Type*} (rawPosterior rawCandidate : BranchPhysicalState X → ℝ)
    {normalizer : ℝ} (hnormalizer : 0 < normalizer)
    (z : BranchPhysicalState X) :
    ‖normalizedRawDensity rawPosterior normalizer z -
        normalizedRawDensity rawCandidate normalizer z‖ =
      (1 / normalizer) * ‖rawPosterior z - rawCandidate z‖ := by
  unfold normalizedRawDensity
  rw [← sub_div, norm_div]
  have hnorm : ‖normalizer‖ = normalizer := by
    rw [Real.norm_eq_abs, abs_of_pos hnormalizer]
  rw [hnorm]
  ring

/-- Exact branch-joint physical TV algebra under a common normalizer.  This is
pure density algebra on the supplied common measure; it is independent of any
nonlinear change-of-variables claim. -/
theorem physicalDensityTV_eq_raw_l1_div_commonNormalizer
    {X : Type*} [MeasurableSpace X]
    (μ : Measure (BranchPhysicalState X))
    (rawPosterior rawCandidate : BranchPhysicalState X → ℝ)
    {normalizer : ℝ} (hnormalizer : 0 < normalizer) :
    physicalDensityTV μ
      (physicalPosteriorDensity rawPosterior normalizer)
      (physicalCandidateDensity rawCandidate normalizer) =
      (1 / (2 * normalizer)) *
        ∫ z, ‖rawPosterior z - rawCandidate z‖ ∂μ := by
  unfold physicalDensityTV
  rw [show (fun z => ‖normalizedRawDensity rawPosterior normalizer z -
      normalizedRawDensity rawCandidate normalizer z‖) =
      fun z => (1 / normalizer) * ‖rawPosterior z - rawCandidate z‖ by
    funext z
    exact norm_normalizedRawDensity_sub rawPosterior rawCandidate hnormalizer z]
  rw [integral_const_mul]
  ring

/-- If the raw branch-joint discrepancy has the exact scalar-tail mass needed
by R7, normalization turns it into the stated physical TV value.  The premise
is deliberately a raw common-measure integral, so it cannot conceal a missing
square-map Jacobian or a branch disintegration. -/
theorem physicalDensityTV_eq_tail_of_raw_l1
    {X : Type*} [MeasurableSpace X]
    (μ : Measure (BranchPhysicalState X))
    (rawPosterior rawCandidate : ℕ → BranchPhysicalState X → ℝ)
    (normalizer tail : ℕ → ℝ)
    (hnormalizer : ∀ n, 0 < normalizer n)
    (hraw_l1 : ∀ n, (∫ z, ‖rawPosterior n z - rawCandidate n z‖ ∂μ) =
      2 * tail n) :
    ∀ n, physicalDensityTV μ
      (physicalPosteriorDensity (rawPosterior n) (normalizer n))
      (physicalCandidateDensity (rawCandidate n) (normalizer n)) =
      tail n / normalizer n := by
  intro n
  rw [physicalDensityTV_eq_raw_l1_div_commonNormalizer μ
    (rawPosterior n) (rawCandidate n) (hnormalizer n), hraw_l1 n]
  field_simp [ne_of_gt (hnormalizer n)]

end
end VPSP.R7BranchJointPosteriorCommonMeasure20260923

#print axioms VPSP.R7BranchJointPosteriorCommonMeasure20260923.norm_normalizedRawDensity_sub
#print axioms VPSP.R7BranchJointPosteriorCommonMeasure20260923.physicalDensityTV_eq_raw_l1_div_commonNormalizer
#print axioms VPSP.R7BranchJointPosteriorCommonMeasure20260923.physicalDensityTV_eq_tail_of_raw_l1
