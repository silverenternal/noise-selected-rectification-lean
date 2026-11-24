import Research.NoiseSelectedRectification.R7LogTailCriticalUniformHeadKernelIntegrableAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

/-!
# Critical scalar log-tail: uniform second-half loss atom

On the literal root head's second half, a root at least two has enough scale
that the root-normalized deficit is uniformly dominated by the elementary
exponential `exp (t - T)`.  This is a pointwise and finite-interval
integrability bridge only; it does not evaluate the resulting integral or
prove a normalizer asymptotic.
-/

namespace VPSP.R7LogTailCriticalSecondHalfAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalHeadComparisonAtom
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom

noncomputable section

/-- On `T/2 < t ≤ T` for a root `T ≥ 2`, the literal weighted cutoff deficit
is bounded by `exp (t - T)`. -/
theorem criticalWeightedDeficit_secondHalf_le_exp
    {L T t : ℝ} (hT : 2 ≤ T) (ht : t ∈ Ioc (T / 2) T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ criticalWeightedDeficit L t ∧
      criticalWeightedDeficit L t ≤ Real.exp (t - T) := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htT : t ≤ T := ht.2
  have htone : 1 ≤ t := by linarith [ht.1]
  rcases critical_root_weighted_head_deficit_le (L := L) (T := T) (t := t)
    (by linarith) ht0 htT rootT with ⟨hnonneg, hbound⟩
  change 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ∧
    scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ≤ Real.exp (t - T)
  refine ⟨hnonneg, ?_⟩
  have htp : 0 < 1 + t := by linarith
  have hratio : (1 + T) / (2 * (1 + t)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + t))).2
    linarith [ht.1]
  have hpowa : t ^ (-((1 : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos htone (by norm_num)
  have hpowb : (1 + t) ^ (-((1 : ℝ) / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hweight : scalarEquation49Weight ((1 : ℝ) / 2) t ≤ 1 := by
    unfold scalarEquation49Weight
    have ha : 0 ≤ t ^ (-((1 : ℝ) / 2)) := Real.rpow_nonneg ht0 _
    have hb : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2)) := by
      exact Real.rpow_nonneg (le_of_lt htp) _
    calc
      t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) ≤
          1 * (1 + t) ^ (-((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hpowa hb
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hpowb (by norm_num)
      _ = 1 := by ring
  calc
    scalarEquation49Weight ((1 : ℝ) / 2) t *
      (1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ≤
        scalarEquation49Weight ((1 : ℝ) / 2) t *
          (Real.exp (t - T) * (1 + T) / (2 * (1 + t))) := hbound
    _ = Real.exp (t - T) *
        (scalarEquation49Weight ((1 : ℝ) / 2) t * ((1 + T) / (2 * (1 + t)))) := by ring
    _ ≤ Real.exp (t - T) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hr0 : 0 ≤ (1 + T) / (2 * (1 + t)) := by
        exact div_nonneg (by linarith) (by positivity)
      calc
        scalarEquation49Weight ((1 : ℝ) / 2) t * ((1 + T) / (2 * (1 + t))) ≤
            1 * ((1 + T) / (2 * (1 + t))) :=
          mul_le_mul_of_nonneg_right hweight hr0
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hratio zero_le_one
        _ = 1 := by ring
    _ = Real.exp (t - T) := by ring



/-- The literal deficit is integrable on the second half of every fixed
nonnegative critical root. -/
theorem integrableOn_criticalWeightedDeficit_secondHalf {L T : ℝ} (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (criticalWeightedDeficit L) (Ioc (T / 2) T) := by
  apply (VPSP.R7LogTailCriticalTruncatedHeadEstimate.integrableOn_criticalHeadLoss
    (L := L) hT rootT).mono_set
  intro t ht
  exact ⟨by linarith [ht.1], ht.2⟩


/-- The elementary translated exponential is integrable on the finite
second-half interval. -/
theorem integrableOn_exp_sub_secondHalf (T : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (t - T)) (Ioc (T / 2) T) := by
  apply (Real.continuous_exp.comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set
  intro t ht
  exact ⟨le_of_lt ht.1, ht.2⟩

/-- The second-half loss integral is bounded by its explicit exponential
majorant whenever the root has scale at least two. -/
theorem criticalWeightedDeficit_secondHalf_setIntegral_le_exp
    {L T : ℝ} (hT : 2 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤
      ∫ t in Ioc (T / 2) T, Real.exp (t - T) := by
  apply integral_mono_ae
    (integrableOn_criticalWeightedDeficit_secondHalf (L := L) (by linarith) rootT)
    (integrableOn_exp_sub_secondHalf T)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (criticalWeightedDeficit_secondHalf_le_exp hT ht rootT).2


/-- The translated exponential has total mass at most one on the root's
second-half interval. -/
theorem setIntegral_exp_sub_secondHalf_le_one {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Ioc (T / 2) T, Real.exp (t - T)) ≤ 1 := by
  have hle : T / 2 ≤ T := by linarith
  have hderiv : ∀ x ∈ uIcc (T / 2) T,
      HasDerivAt (fun z : ℝ => Real.exp (z - T)) (Real.exp (x - T)) x := by
    intro x hx
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (x - T)).comp x ((hasDerivAt_id x).sub_const T)
  have hint : IntervalIntegrable (fun z : ℝ => Real.exp (z - T)) volume (T / 2) T :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hle] at hftc
  rw [hftc]
  have hnonneg : 0 ≤ Real.exp (T / 2 - T) := Real.exp_nonneg _
  have hone : Real.exp (T - T) = 1 := by norm_num
  rw [hone]
  linarith

/-- Combining the literal second-half comparison with the elementary mass
calculation yields a uniform bound of one. -/
theorem criticalWeightedDeficit_secondHalf_setIntegral_le_one
    {L T : ℝ} (hT : 2 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤ 1 :=
  (criticalWeightedDeficit_secondHalf_setIntegral_le_exp hT rootT).trans
    (setIntegral_exp_sub_secondHalf_le_one (by linarith))


/-- At every physical cutoff `L ≥ 1`, nonnegative critical roots meet the
scale premise automatically, so the literal second-half loss has mass at most
one. -/
theorem criticalWeightedDeficit_secondHalf_setIntegral_le_one_of_one_le_L
    {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc (T / 2) T, criticalWeightedDeficit L t) ≤ 1 := by
  have hrootlower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
    hT rootT
  exact criticalWeightedDeficit_secondHalf_setIntegral_le_one (by linarith) rootT

end
end VPSP.R7LogTailCriticalSecondHalfAtom

#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.criticalWeightedDeficit_secondHalf_le_exp
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.integrableOn_criticalWeightedDeficit_secondHalf
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.integrableOn_exp_sub_secondHalf
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.criticalWeightedDeficit_secondHalf_setIntegral_le_exp
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.setIntegral_exp_sub_secondHalf_le_one
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.criticalWeightedDeficit_secondHalf_setIntegral_le_one
#print axioms VPSP.R7LogTailCriticalSecondHalfAtom.criticalWeightedDeficit_secondHalf_setIntegral_le_one_of_one_le_L
