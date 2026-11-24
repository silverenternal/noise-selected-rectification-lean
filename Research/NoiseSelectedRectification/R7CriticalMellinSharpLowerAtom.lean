import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Critical scalar log-tail: sharp-leading truncated Mellin lower bound

The critical untruncated Mellin weight dominates `(1+t)⁻¹` pointwise.  This
yields a unit-leading logarithmic lower bound for finite truncations and, via
the existing finite-head bridge, for the literal cutoff normalizer.
-/

namespace VPSP.R7CriticalMellinSharpLowerAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerHeadBridgeAtom

noncomputable section

/-- The critical Mellin weight dominates the shifted harmonic kernel at every
positive point. -/
theorem inv_one_add_le_criticalMellinWeight {t : ℝ} (ht : 0 < t) :
    (1 + t)⁻¹ ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have h1t : 0 < 1 + t := by linarith
  have hle : t ≤ 1 + t := by linarith
  have hpow : (1 + t) ^ (-((1 : ℝ) / 2)) ≤ t ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos ht hle (by norm_num)
  have hq0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2)) := by positivity
  have hsquare : (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) =
      (1 + t)⁻¹ := by
    rw [← Real.rpow_add h1t]
    norm_num [Real.rpow_neg_one]
  unfold scalarEquation49Weight
  calc
    (1 + t)⁻¹ = (1 + t) ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) :=
      hsquare.symm
    _ ≤ t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hpow hq0

/-- Exact shifted-harmonic mass on a finite nonnegative head. -/
theorem setIntegral_inv_one_add_Ioc_zero_eq_log_one_add {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, (1 + t)⁻¹) = Real.log (1 + T) := by
  have hcont : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (uIcc 0 T) := by
    apply ContinuousOn.inv₀
    · exact (continuousOn_const.add continuousOn_id)
    · intro t ht
      have ht0 : 0 ≤ t := by
        rw [uIcc_of_le hT] at ht
        exact ht.1
      linarith
  have hinter : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) volume 0 T :=
    hcont.intervalIntegrable
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹) t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [uIcc_of_le hT] at ht
      exact ht.1
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      rw [show (fun x : ℝ => 1 + x) = ((fun _ : ℝ => 1) + id) by
        funext x
        rfl]
      simpa only [zero_add] using (hasDerivAt_const t 1).add (hasDerivAt_id t)
    change HasDerivAt (Real.log ∘ fun x : ℝ => 1 + x) ((1 + t)⁻¹) t
    simpa [Function.comp_def, one_div] using
      (Real.hasDerivAt_log (by linarith : 1 + t ≠ 0)).comp t hadd
  have hftc : (∫ t in (0 : ℝ)..T, (1 + t)⁻¹) =
      Real.log (1 + T) - Real.log (1 + 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinter
  rw [intervalIntegral.integral_of_le hT] at hftc
  simpa using hftc

/-- A unit-leading logarithmic lower bound for the finite critical Mellin
mass, stronger than `log T ≤ M_T` when `T ≥ 1`. -/
theorem log_one_add_le_criticalMellinMass {T : ℝ} (hT : 0 ≤ T) :
    Real.log (1 + T) ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    integrableOn_criticalMellinWeight_Ioc hT
  have hshift : IntegrableOn (fun t : ℝ => (1 + t)⁻¹) (Ioc 0 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    apply ContinuousOn.inv₀
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      linarith [ht.1]
  rw [← setIntegral_inv_one_add_Ioc_zero_eq_log_one_add hT]
  apply integral_mono_ae hshift hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact inv_one_add_le_criticalMellinWeight ht.1

/-- Requested unit-leading logarithmic lower bound for every truncation
`T ≥ 1`. -/
theorem log_le_criticalMellinMass {T : ℝ} (hT : 1 ≤ T) :
    Real.log T ≤ ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have h1Tpos : 0 < 1 + T := by linarith
  calc
    Real.log T ≤ Real.log (1 + T) :=
      Real.strictMonoOn_log.monotoneOn hTpos h1Tpos (by linarith)
    _ ≤ ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t :=
      log_one_add_le_criticalMellinMass (by linarith)

/-- The literal critical cutoff normalizer inherits the unit-leading lower
bound through the finite-head deficit bridge. -/
theorem log_sub_two_le_critical_normalizer
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    Real.log T - 2 ≤ scalarEquation49K L ((1 : ℝ) / 2) := by
  have hmass := log_le_criticalMellinMass hT
  have hbridge := criticalMellinWeight_head_sub_two_le_scalarEquation49K hT rootT
  linarith

end
end VPSP.R7CriticalMellinSharpLowerAtom

#print axioms VPSP.R7CriticalMellinSharpLowerAtom.inv_one_add_le_criticalMellinWeight
#print axioms VPSP.R7CriticalMellinSharpLowerAtom.setIntegral_inv_one_add_Ioc_zero_eq_log_one_add
#print axioms VPSP.R7CriticalMellinSharpLowerAtom.log_one_add_le_criticalMellinMass
#print axioms VPSP.R7CriticalMellinSharpLowerAtom.log_le_criticalMellinMass
#print axioms VPSP.R7CriticalMellinSharpLowerAtom.log_sub_two_le_critical_normalizer
