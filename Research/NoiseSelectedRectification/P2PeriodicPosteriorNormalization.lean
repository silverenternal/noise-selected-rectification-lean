import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass

/-!
# Reusable normalization algebra for the periodic P2 route

This module deliberately formalizes only the scalar algebra shared by every
periodic simple-root posterior proof.  It does not assert that a general
profile has a posterior-law limit.  The analytic inputs (sheet DCT, literal
complement control, and positivity of the limiting evidence) remain explicit
obligations in P2.
-/

namespace VPSP.P2PeriodicPosteriorNormalization

open Filter Topology

noncomputable section

/-- Dividing numerator and evidence by the same positive noise scale leaves
the normalized observable unchanged.  This is the exact algebraic bridge
between the COV/DCT quantities and the normalized posterior. -/
theorem normalized_ratio_eq_inv_scale_ratio
    {epsilon numerator evidence : ℝ} (hepsilon : 0 < epsilon) (hevidence : evidence ≠ 0) :
    numerator / evidence =
      (epsilon⁻¹ * numerator) / (epsilon⁻¹ * evidence) := by
  field_simp [ne_of_gt hepsilon, hevidence]

/-- The codimension gap remains visible after normalization: an
unnormalised `epsilon²` isolated budget divided by a positive linear evidence
lower bound is at most linear in `epsilon`. -/
theorem normalized_quadratic_over_linear_le
    {epsilon isolated evidence isolated_bound evidence_lower : ℝ}
    (hepsilon : 0 < epsilon) (_hisolated_nonneg : 0 ≤ isolated)
    (hisolated : isolated ≤ isolated_bound * epsilon ^ 2)
    (hbound_nonneg : 0 ≤ isolated_bound)
    (hevidence : evidence_lower * epsilon ≤ evidence)
    (hevidence_lower_pos : 0 < evidence_lower) :
    isolated / evidence ≤ (isolated_bound / evidence_lower) * epsilon := by
  have hevidence_pos : 0 < evidence := by
    exact lt_of_lt_of_le (mul_pos hevidence_lower_pos hepsilon) hevidence
  have hnumerator_bound : 0 ≤ isolated_bound * epsilon ^ 2 := by positivity
  calc
    isolated / evidence ≤ (isolated_bound * epsilon ^ 2) / evidence :=
      div_le_div_of_nonneg_right hisolated hevidence_pos.le
    _ ≤ (isolated_bound * epsilon ^ 2) / (evidence_lower * epsilon) :=
      div_le_div_of_nonneg_left hnumerator_bound
        (mul_pos hevidence_lower_pos hepsilon) hevidence
    _ = (isolated_bound / evidence_lower) * epsilon := by
      field_simp [ne_of_gt hepsilon, ne_of_gt hevidence_lower_pos]

/-- Quotient convergence after the natural `epsilon` rescaling.  P2 uses
this only after proving the numerator and evidence limits independently. -/
theorem tendsto_normalized_ratio_of_inv_scale
    {numerator evidence : ℝ → ℝ} {limit_numerator limit_evidence : ℝ}
    (hnum : Tendsto (fun epsilon : ℝ => epsilon⁻¹ * numerator epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 limit_numerator))
    (hden : Tendsto (fun epsilon : ℝ => epsilon⁻¹ * evidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 limit_evidence))
    (hlimit : limit_evidence ≠ 0)
    (hpositive : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < evidence epsilon) :
    Tendsto (fun epsilon : ℝ => numerator epsilon / evidence epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (limit_numerator / limit_evidence)) := by
  have hquot := hnum.div hden hlimit
  have hnoise_pos : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), 0 < epsilon := by
    exact self_mem_nhdsWithin
  apply Tendsto.congr' ?_ hquot
  filter_upwards [hpositive, hnoise_pos] with epsilon hevidence hepsilon_pos
  exact (normalized_ratio_eq_inv_scale_ratio hepsilon_pos (ne_of_gt hevidence)).symm

end

end VPSP.P2PeriodicPosteriorNormalization

#print axioms VPSP.P2PeriodicPosteriorNormalization.normalized_ratio_eq_inv_scale_ratio
#print axioms VPSP.P2PeriodicPosteriorNormalization.normalized_quadratic_over_linear_le
#print axioms VPSP.P2PeriodicPosteriorNormalization.tendsto_normalized_ratio_of_inv_scale
