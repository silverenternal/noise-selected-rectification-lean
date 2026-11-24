import Research.NoiseSelectedRectification.R7LogTailScalarIntegrableRegime

/-!
# Critical scalar log-tail: divergence of the untruncated Mellin weight

The critical untruncated equation-(49) Mellin weight has a harmonic lower
tail.  This module does not concern the soft-cutoff integrand.
-/

namespace VPSP.R7CriticalUntruncatedWeightNonintegrableAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer

noncomputable section

/-- On the tail `t ≥ 1`, the critical untruncated Mellin weight dominates
one half of the harmonic kernel. -/
theorem harmonic_half_le_criticalUntruncatedWeight {t : ℝ} (ht : 1 ≤ t) :
    (2 * t)⁻¹ ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have ht0 : 0 < t := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hle : t ≤ 1 + t := by linarith
  have hpow : (1 + t) ^ (-((1 : ℝ) / 2)) ≤ t ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos ht0 hle (by norm_num)
  have hq0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2)) := by positivity
  have hsquare : (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) =
      (1 + t)⁻¹ := by
    rw [← Real.rpow_add h1t]
    norm_num [Real.rpow_neg_one]
  have htail : (2 * t)⁻¹ ≤ (1 + t)⁻¹ := by
    have h : 1 / (2 * t) ≤ 1 / (1 + t) := by
      apply one_div_le_one_div_of_le h1t
      nlinarith
    simpa only [one_div] using h
  unfold scalarEquation49Weight
  calc
    (2 * t)⁻¹ ≤ (1 + t)⁻¹ := htail
    _ = (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) := hsquare.symm
    _ ≤ t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hpow hq0

/-- The bare critical equation-(49) weight is not integrable on the positive
ray.  The obstruction is its harmonic tail; this makes no statement about
soft-cutoff regularization. -/
theorem not_integrableOn_criticalUntruncatedWeight :
    ¬ IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioi (0 : ℝ)) := by
  intro hw
  have htail : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioi (1 : ℝ)) :=
    hw.mono (Ioi_subset_Ioi (by norm_num)) le_rfl
  have hscaled : IntegrableOn (fun t : ℝ => 2 * scalarEquation49Weight ((1 : ℝ) / 2) t)
      (Ioi (1 : ℝ)) := htail.const_mul 2
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi (1 : ℝ)) := by
    apply hscaled.mono'
    · exact measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := ht.le
    have hlow := harmonic_half_le_criticalUntruncatedWeight ht1
    have hinv0 : 0 ≤ t⁻¹ := inv_nonneg.mpr (by linarith)
    have hw0 : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
      unfold scalarEquation49Weight
      positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hinv0]
    have hrewrite : (2 * t)⁻¹ = (2 : ℝ)⁻¹ * t⁻¹ := by
      rw [mul_inv_rev]
      ring
    rw [hrewrite] at hlow
    norm_num at hlow ⊢
    linarith
  exact not_integrableOn_Ioi_inv hinv

end
end VPSP.R7CriticalUntruncatedWeightNonintegrableAtom

#print axioms VPSP.R7CriticalUntruncatedWeightNonintegrableAtom.harmonic_half_le_criticalUntruncatedWeight
#print axioms VPSP.R7CriticalUntruncatedWeightNonintegrableAtom.not_integrableOn_criticalUntruncatedWeight
