import Research.NoiseSelectedRectification.R7CriticalFullEscapeDensityAEPointwise20260924
import Research.NoiseSelectedRectification.R7ScheffeL1Middleware20260924

/-!
# Canonical R7 posterior-to-uniform escape TV limit

This module closes the conventional uniform-target endpoint.  Scheffe's
lemma is applied to the literal real density of the pushed-forward physical
posterior and the fair-sign uniform target on the same positive escape
reference; the final statement is then transported through the already
proved equality between half-L1 and measurable-event supremum TV.
-/

namespace VPSP.R7CanonicalUniformEscapeTVLimit20260924

open Filter MeasureTheory Topology
open VPSP.R4ConventionalSetwiseTVBridge20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7CriticalRootSelection20260924
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7UniformEscapeTargetMiddleware20260924
open VPSP.R7CriticalFullEscapeDensityAEPointwise20260924
open VPSP.R7ScheffeL1Middleware20260924
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923

noncomputable section

/-- The literal canonical full-posterior escape densities converge in `L¹`
to the fair-sign uniform target density on the fixed positive escape
reference. -/
theorem tendsto_selectedCriticalRoots_fullEscapeDensity_l1_uniform_zero :
    Tendsto (fun n : ℕ =>
      ∫ z, |(fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ))
          ((1 : ℝ) / 2)
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) z).toReal -
        uniformEscapeTargetDensity z| ∂escapePositiveReference)
      atTop (𝓝 0) := by
  apply tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg_of_integral_eq
    escapePositiveReference
    (fun n z => (fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ))
      ((1 : ℝ) / 2)
      (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) z).toReal)
    uniformEscapeTargetDensity
  · intro n
    exact (fullEscapeReferenceProbabilityDensityCertificate
      (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
      (criticalManuscriptEscapeScale (criticalRootSequence (n + 1)))
      (criticalManuscriptEscapeScale_pos_succ criticalRootSequence
        criticalRootSequence_nonneg criticalRootSequence_spec n)).integrable
  · exact uniformEscapeTargetProbabilityDensityCertificate.integrable
  · intro n
    exact Filter.Eventually.of_forall
      (fullEscapeReferenceProbabilityDensityCertificate
        (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
        (criticalManuscriptEscapeScale (criticalRootSequence (n + 1)))
        (criticalManuscriptEscapeScale_pos_succ criticalRootSequence
          criticalRootSequence_nonneg criticalRootSequence_spec n)).nonneg
  · exact Filter.Eventually.of_forall
      uniformEscapeTargetProbabilityDensityCertificate.nonneg
  · exact ae_tendsto_selectedCriticalRoots_fullEscapeReferenceDensity_toReal_uniform
  · intro n
    rw [(fullEscapeReferenceProbabilityDensityCertificate
      (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
      (criticalManuscriptEscapeScale (criticalRootSequence (n + 1)))
      (criticalManuscriptEscapeScale_pos_succ criticalRootSequence
        criticalRootSequence_nonneg criticalRootSequence_spec n)).integral_eq_one,
      uniformEscapeTargetProbabilityDensityCertificate.integral_eq_one]

/-- Consequently the exact common-reference half-`L¹` functional tends to
zero. -/
theorem tendsto_selectedCriticalRoots_fullToUniform_physicalDensityTV_zero :
    Tendsto (fun n : ℕ =>
      physicalDensityTV escapePositiveReference
        (fun z => (fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ))
          ((1 : ℝ) / 2)
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) z).toReal)
        uniformEscapeTargetDensity)
      atTop (𝓝 0) := by
  have h := tendsto_selectedCriticalRoots_fullEscapeDensity_l1_uniform_zero
  have hhalf := h.const_mul ((1 : ℝ) / 2)
  simpa [physicalDensityTV, Real.norm_eq_abs] using hhalf

/-- Final canonical theorem: after the literal physical-to-tagged and escape
maps, the actual posterior converges to the fair-sign uniform interval law in
the conventional supremum over measurable events. -/
theorem tendsto_selectedCriticalRoots_actualFullToUniformSetwiseTV_zero :
    Tendsto (fun n : ℕ =>
      sSup (measureEventDiscrepancies
        (escapeProjected
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1)))
          (Measure.map
            (VPSP.R7SelectedRootTaggedRestrictionTransport20260923.r7PhysicalToTaggedMap
              (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2))
            (scalarPhysicalPosteriorMeasure (((n + 1 : ℕ) : ℝ))
              ((1 : ℝ) / 2))))
        uniformEscapeTargetMeasure))
      atTop (𝓝 0) := by
  apply tendsto_selectedCriticalRoots_fullToUniform_physicalDensityTV_zero.congr'
  filter_upwards [] with n
  exact (actualFullToUniformSetwiseTV_eq_densityTV
    (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
    (criticalManuscriptEscapeScale (criticalRootSequence (n + 1)))
    (criticalManuscriptEscapeScale_pos_succ criticalRootSequence
      criticalRootSequence_nonneg criticalRootSequence_spec n)).symm

end
end VPSP.R7CanonicalUniformEscapeTVLimit20260924

#print axioms VPSP.R7CanonicalUniformEscapeTVLimit20260924.tendsto_selectedCriticalRoots_fullEscapeDensity_l1_uniform_zero
#print axioms VPSP.R7CanonicalUniformEscapeTVLimit20260924.tendsto_selectedCriticalRoots_fullToUniform_physicalDensityTV_zero
#print axioms VPSP.R7CanonicalUniformEscapeTVLimit20260924.tendsto_selectedCriticalRoots_actualFullToUniformSetwiseTV_zero
