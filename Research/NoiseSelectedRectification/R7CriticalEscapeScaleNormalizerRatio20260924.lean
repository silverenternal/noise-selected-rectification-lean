import Research.NoiseSelectedRectification.R7CriticalNormalizerNatAsymptoticAtom
import Research.NoiseSelectedRectification.R7CriticalManuscriptEscapeScaleGrowth20260924
import Research.NoiseSelectedRectification.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
import Research.NoiseSelectedRectification.R7CriticalRootSelection20260924

/-!
# R7 critical manuscript-scale / normalizer ratio

This module keeps the literal successor indexing used by the physical escape
law and proves that its manuscript scale divided by the equation-(49)
normalizer tends to one.  It uses ratio asymptotics, so it does not introduce
the false all-index premise `1 ≤ T 0` (the cutoff-zero critical root is zero).
-/

namespace VPSP.R7CriticalEscapeScaleNormalizerRatio20260924

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7CriticalRootNatAsymptoticAtom
open VPSP.R7CriticalNormalizerNatAsymptoticAtom
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7CriticalRootSelection20260924

noncomputable section

/-- The manuscript logarithmic scale has the same leading `log(n+1)` scale
as the natural critical normalizer. -/
theorem tendsto_criticalManuscriptEscapeScale_succ_div_log_nat_succ_one
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      criticalManuscriptEscapeScale (T (n + 1)) /
        Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hrootRatio : Tendsto (fun n : ℕ =>
      T (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
    (tendsto_critical_roots_div_two_mul_nat T hT hroot).comp
      (tendsto_add_atTop_nat 1)
  have hTdiv : Tendsto (fun n : ℕ =>
      T (n + 1) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 2) := by
    have h := hrootRatio.const_mul (2 : ℝ)
    convert h using 1
    · funext n
      ring
    · norm_num
  have hinv : Tendsto (fun n : ℕ =>
      (1 : ℝ) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    by
      simpa [Nat.cast_add] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : Tendsto (fun n : ℕ =>
      (1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 2) := by
    simpa [add_div] using hinv.add hTdiv
  have hlogRatio : Tendsto (fun n : ℕ =>
      Real.log ((1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ)))) atTop
      (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hratio
  have hlogNat : Tendsto (fun n : ℕ => Real.log (((n + 1 : ℕ) : ℝ)))
      atTop atTop := by
    exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have herror : Tendsto (fun n : ℕ =>
      Real.log ((1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ))) /
        Real.log (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    hlogRatio.div_atTop hlogNat
  have hone : Tendsto (fun n : ℕ => 1 +
      Real.log ((1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ))) /
        Real.log (((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add herror
  apply hone.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := hmpos.ne'
  have hlogne : Real.log (((n + 1 : ℕ) : ℝ)) ≠ 0 := by
    apply ne_of_gt
    exact Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
  have hnumpos : 0 < 1 + T (n + 1) := by linarith [hT (n + 1)]
  have hratne : (1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ)) ≠ 0 :=
    div_ne_zero hnumpos.ne' hmne
  have hmul : (((n + 1 : ℕ) : ℝ)) *
      ((1 + T (n + 1)) / (((n + 1 : ℕ) : ℝ))) = 1 + T (n + 1) := by
    field_simp
  have hlog := Real.log_mul hmne hratne
  rw [hmul] at hlog
  unfold criticalManuscriptEscapeScale
  rw [hlog]
  field_simp [hlogne]

/-- On the exact successor indexing used by the R7 escape posterior, the
manuscript scale and literal equation-(49) normalizer are asymptotically
equal. -/
theorem tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      criticalManuscriptEscapeScale (T (n + 1)) /
        scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2))
      atTop (𝓝 1) := by
  have hA := tendsto_criticalManuscriptEscapeScale_succ_div_log_nat_succ_one
    T hT hroot
  have hK : Tendsto (fun n : ℕ =>
      scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) /
        Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    (tendsto_critical_normalizer_div_log_nat T hT hroot).comp
      (tendsto_add_atTop_nat 1)
  have hquot := hA.div hK one_ne_zero
  have heq :
      ((fun n : ℕ => criticalManuscriptEscapeScale (T (n + 1)) /
          Real.log ((n + 1 : ℕ) : ℝ)) /
        (fun n : ℕ => scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) /
          Real.log ((n + 1 : ℕ) : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => criticalManuscriptEscapeScale (T (n + 1)) /
          scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlogne : Real.log (((n + 1 : ℕ) : ℝ)) ≠ 0 := by
      apply ne_of_gt
      exact Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
    have hKpos := scalarEquation49K_pos_from_physical
      (((n + 1 : ℕ) : ℝ)) ((1 : ℝ) / 2)
    change
      (criticalManuscriptEscapeScale (T (n + 1)) /
          Real.log ((n + 1 : ℕ) : ℝ)) /
        (scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) /
          Real.log ((n + 1 : ℕ) : ℝ)) =
      criticalManuscriptEscapeScale (T (n + 1)) /
        scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
    field_simp [hlogne, hKpos.ne']
  simpa using hquot.congr' heq

/-- Fully instantiated scale/normalizer ratio for the canonical selected
critical roots used by the literal escape posterior theorem. -/
theorem tendsto_selectedCriticalRoots_escapeScale_div_scalarEquation49K_one :
    Tendsto (fun n : ℕ =>
      criticalManuscriptEscapeScale (criticalRootSequence (n + 1)) /
        scalarEquation49K ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2))
      atTop (𝓝 1) :=
  tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one
    criticalRootSequence criticalRootSequence_nonneg criticalRootSequence_spec

end
end VPSP.R7CriticalEscapeScaleNormalizerRatio20260924

#print axioms VPSP.R7CriticalEscapeScaleNormalizerRatio20260924.tendsto_criticalManuscriptEscapeScale_succ_div_log_nat_succ_one
#print axioms VPSP.R7CriticalEscapeScaleNormalizerRatio20260924.tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one
#print axioms VPSP.R7CriticalEscapeScaleNormalizerRatio20260924.tendsto_selectedCriticalRoots_escapeScale_div_scalarEquation49K_one
