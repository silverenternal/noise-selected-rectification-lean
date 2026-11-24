import Research.NoiseSelectedRectification.R7CriticalSourceQLPointwiseLimit20260924

/-!
# R7 canonical full escape density: almost-everywhere pointwise limit

This module transports the literal successor-indexed pointwise limits for
`criticalSourceQL` through the exact finite-parameter identity for
`fullEscapeReferenceDensity`.  The statement is made directly over
`escapePositiveReference`; only the two endpoint fibres `r = 0` and `r = 1`
are discarded.
-/

namespace VPSP.R7CriticalFullEscapeDensityAEPointwise20260924

open Filter MeasureTheory Set Topology
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7FullEscapeQLInterface20260924
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7CriticalRootSelection20260924
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7CriticalSourceQLPointwiseLimit20260924
open VPSP.R7UniformEscapeTargetMiddleware20260924

noncomputable section

/-- Relative to the literal positive escape reference, the zero and unit
escape-coordinate fibres are null.  Positivity itself comes from the
restriction defining that reference. -/
lemma ae_escape_coordinate_pos_ne_one :
    ∀ᵐ z : EscapeSign × ℝ ∂escapePositiveReference,
      0 < z.2 ∧ z.2 ≠ 1 := by
  have hne : ∀ᵐ z : EscapeSign × ℝ ∂escapeReference, z.2 ≠ 1 := by
    unfold escapeReference
    refine (Measure.ae_prod_iff_ae_ae ?_).2 ?_
    · have hs : {x : EscapeSign × ℝ | x.2 ≠ 1} =
          (Prod.snd ⁻¹' ({1} : Set ℝ))ᶜ := by
        ext x
        simp
      rw [hs]
      exact ((measurableSet_singleton (1 : ℝ)).preimage measurable_snd).compl
    · exact Filter.Eventually.of_forall fun _ => volume.ae_ne 1
  have hne' : ∀ᵐ z : EscapeSign × ℝ ∂escapePositiveReference, z.2 ≠ 1 := by
    exact ae_restrict_of_ae hne
  have hmem : ∀ᵐ z : EscapeSign × ℝ ∂escapePositiveReference,
      z ∈ (Set.univ : Set EscapeSign) ×ˢ Ioi (0 : ℝ) := by
    unfold escapePositiveReference
    exact ae_restrict_mem measurableSet_escapePositive
  filter_upwards [hmem, hne'] with z hz hzne
  exact ⟨hz.2, hzne⟩

/-- The canonical successor-indexed real full-posterior escape density tends
almost everywhere, relative to the exact conventional positive reference, to
the fair-sign uniform density on `(0,1]`. -/
theorem ae_tendsto_selectedCriticalRoots_fullEscapeReferenceDensity_toReal_uniform :
    ∀ᵐ z : EscapeSign × ℝ ∂escapePositiveReference,
      Tendsto (fun n : ℕ =>
        (fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) z).toReal)
        atTop (𝓝 (uniformEscapeTargetDensity z)) := by
  filter_upwards [ae_escape_coordinate_pos_ne_one] with z hz
  rcases z with ⟨s, r⟩
  simp only at hz ⊢
  rcases lt_or_gt_of_ne hz.2 with hrlt | hrgt
  · have hsource := tendsto_selectedCriticalRoots_criticalSourceQL_one hz.1 hrlt
    have hhalf : Tendsto (fun n : ℕ =>
        criticalSourceQL (((n + 1 : ℕ) : ℝ))
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r / 2)
        atTop (𝓝 ((1 : ℝ) / 2)) := by
      simpa using hsource.div_const 2
    have heq : ∀ n : ℕ,
        (fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) (s, r)).toReal =
        criticalSourceQL (((n + 1 : ℕ) : ℝ))
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r / 2 := by
      intro n
      apply fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root
      · exact criticalRootSequence_nonneg (n + 1)
      · exact criticalRootSequence_spec (n + 1)
      · rfl
      · exact criticalManuscriptEscapeScale_pos_succ criticalRootSequence
          criticalRootSequence_nonneg criticalRootSequence_spec n
      · exact hz.1
      · exact scalarEquation49K_pos_from_physical _ _
    simpa [uniformEscapeTargetDensity, hz.1, hrlt.le] using
      hhalf.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  · have hsource := tendsto_selectedCriticalRoots_criticalSourceQL_zero hrgt
    have hhalf : Tendsto (fun n : ℕ =>
        criticalSourceQL (((n + 1 : ℕ) : ℝ))
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r / 2)
        atTop (𝓝 0) := by
      simpa using hsource.div_const 2
    have heq : ∀ n : ℕ,
        (fullEscapeReferenceDensity (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) (s, r)).toReal =
        criticalSourceQL (((n + 1 : ℕ) : ℝ))
          (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r / 2 := by
      intro n
      apply fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root
      · exact criticalRootSequence_nonneg (n + 1)
      · exact criticalRootSequence_spec (n + 1)
      · rfl
      · exact criticalManuscriptEscapeScale_pos_succ criticalRootSequence
          criticalRootSequence_nonneg criticalRootSequence_spec n
      · exact hz.1
      · exact scalarEquation49K_pos_from_physical _ _
    simpa [uniformEscapeTargetDensity, not_le.mpr hrgt] using
      hhalf.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

end
end VPSP.R7CriticalFullEscapeDensityAEPointwise20260924

#print axioms VPSP.R7CriticalFullEscapeDensityAEPointwise20260924.ae_escape_coordinate_pos_ne_one
#print axioms VPSP.R7CriticalFullEscapeDensityAEPointwise20260924.ae_tendsto_selectedCriticalRoots_fullEscapeReferenceDensity_toReal_uniform
