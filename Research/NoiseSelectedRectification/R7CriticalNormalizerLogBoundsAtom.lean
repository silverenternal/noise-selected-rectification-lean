import Research.NoiseSelectedRectification.R7CriticalUniformTailMassAtom
import Research.NoiseSelectedRectification.R7CriticalMellinDivergenceAtom
import Research.NoiseSelectedRectification.R7CriticalMellinInitialSegmentAtom
import Research.NoiseSelectedRectification.R7CriticalMellinUpperAtom
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom

/-!
# Critical scalar log-tail: quantitative root-truncated normalizer bounds

For a literal nonnegative critical root `T ≥ 1`, this module combines finite
head and tail estimates into coarse logarithmic bounds for equation-(49)'s
literal cutoff normalizer.  It states bounds only, not an asymptotic formula.
-/

namespace VPSP.R7CriticalNormalizerLogBoundsAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalMellinDivergenceAtom
open VPSP.R7CriticalMellinInitialSegmentAtom
open VPSP.R7CriticalMellinUpperAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom

noncomputable section

/-- The root-truncated critical Mellin mass is bounded above by its initial
mass two plus the harmonic tail `log T`. -/
theorem criticalMellinMass_le_two_add_log {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ 2 + Real.log T := by
  have hw : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) :=
    integrableOn_criticalMellinWeight_Ioc (by linarith)
  have hw1 : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 1 T) :=
    hw.mono_set (by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩)
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_inv₀.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
  have htail : (∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ Real.log T := by
    calc
      (∫ t in Ioc 1 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤
          ∫ t in Ioc 1 T, t⁻¹ := by
        apply integral_mono_ae hw1 hinv
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact criticalMellinWeight_le_inv (by linarith [ht.1])
      _ = Real.log T := by
        rw [← intervalIntegral.integral_of_le hT,
          integral_inv_of_pos (by norm_num) (by linarith)]
        norm_num
  have hzero : IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 1) :=
    integrableOn_criticalMellinWeight_Ioc (by norm_num)
  have hsplit : Ioc 0 1 ∪ Ioc 1 T = Ioc 0 T :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) hT
  rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioc.mpr (by simp)) measurableSet_Ioc hzero hw1]
  linarith [setIntegral_criticalMellinWeight_Ioc_zero_one_le_two]

/-- The finite-root normalizer has a logarithmic lower bound. -/
theorem critical_normalizer_log_lower
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    ((1 : ℝ) / 2) * Real.log T - 2 ≤ scalarEquation49K L ((1 : ℝ) / 2) := by
  have hmass := half_mul_log_le_criticalMellinMass hT
  have hbridge := criticalMellinWeight_head_sub_two_le_scalarEquation49K hT rootT
  linarith

/-- The finite-root normalizer has a coarse logarithmic upper bound. -/
theorem critical_normalizer_log_upper
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) ≤ Real.log T + 6 := by
  have htail := scalarEquation49K_critical_le_truncatedMellinMass_add_four hT rootT
  have hmass := criticalMellinMass_le_two_add_log hT
  linarith

/-- Combined coarse logarithmic bracket for every literal critical root with
`T ≥ 1`.  This is not an assertion of a sharp asymptotic constant. -/
theorem critical_normalizer_log_bounds
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    ((1 : ℝ) / 2) * Real.log T - 2 ≤ scalarEquation49K L ((1 : ℝ) / 2) ∧
      scalarEquation49K L ((1 : ℝ) / 2) ≤ Real.log T + 6 :=
  ⟨critical_normalizer_log_lower hT rootT, critical_normalizer_log_upper hT rootT⟩

/-- Sharper root-truncated upper bound for the cutoff normalizer: at every
literal critical root `T ≥ 1`, the actual tail mass is at most `4 / T`.  Combined
with the head bound `M_T ≤ 2 + log T`, this gives `K ≤ log T + 2 + 4/T`.
The bridge isolates the decay-tail half. -/
theorem scalarEquation49K_critical_le_truncatedMellinMass_add_four_div
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) ≤
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) + 4 / T := by
  unfold scalarEquation49K
  have hset : Ioc 0 T ∪ Ioi T = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have hall : IntegrableOn (criticalActualIntegrand L) (Ioi 0) := by
    unfold criticalActualIntegrand
    exact integrableOn_criticalActualIntegrand_Ioi hT rootT
  have hhead : IntegrableOn (criticalActualIntegrand L) (Ioc 0 T) :=
    hall.mono_set (fun t ht => ht.1)
  have htail : IntegrableOn (criticalActualIntegrand L) (Ioi T) :=
    hall.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ T))
  have hsplit : (∫ t in Ioi (0 : ℝ), criticalActualIntegrand L t) =
      (∫ t in Ioc 0 T, criticalActualIntegrand L t) +
        ∫ t in Ioi T, criticalActualIntegrand L t := by
    calc
      (∫ t in Ioi (0 : ℝ), criticalActualIntegrand L t) =
          ∫ t in Ioc 0 T ∪ Ioi T, criticalActualIntegrand L t := by rw [hset]
      _ = _ := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hhead htail
  change (∫ t in Ioi (0 : ℝ), criticalActualIntegrand L t) ≤ _
  rw [hsplit]
  exact add_le_add
    (criticalActualIntegrand_head_setIntegral_le_criticalMellinMass hT rootT)
    (criticalActualIntegrand_tail_setIntegral_le_four_div hT rootT)

/-- Sharper logarithmic upper bound for the cutoff normalizer at every
literal critical root `T ≥ 2`: `K(L,1/2) ≤ log T + 4`.  Save of 2 over the
coarse bound, via the decay tail `4/T ≤ 2`. -/
theorem critical_normalizer_log_upper_sharp
    {L T : ℝ} (hT : 2 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) ≤ Real.log T + 4 := by
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hbridge := scalarEquation49K_critical_le_truncatedMellinMass_add_four_div hT1 rootT
  have hmass := criticalMellinMass_le_two_add_log hT1
  have hfour : (4 : ℝ) / T ≤ 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hT)]
    nlinarith
  linarith

/-- Tighter constant envelope for the cutoff normalizer at every literal
critical root with `L ≥ 1` and `T ≥ 2`:

  `K(L,1/2) - log(2L) ≤ log 2 + 4`.

The proof uses the sharp upper bound `K ≤ log T + 4` together with the
root-bracket `2L ≤ T ≤ 4L` (from `two_mul_L_le_of_critical_root` and
`critical_root_le_four_mul_L`).  Hence `T/(2L) ≤ 2` and
`log(T/(2L)) ≤ log 2`, giving

  `K - log(2L) ≤ log T - log(2L) + 4 = log(T/(2L)) + 4 ≤ log 2 + 4`.

This is a constant envelope independent of the `log(2L)` growth; it
isolates the `T/(2L)` ratio contribution at the constant `log 2`. -/
theorem critical_normalizer_log_upper_tight
    {L T : ℝ} (hL : 1 ≤ L) (hT : 2 ≤ T)
    (hT_nonneg : 0 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) - Real.log (2 * L) ≤ Real.log 2 + 4 := by
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT
  have hsharp := critical_normalizer_log_upper_sharp hT rootT
  have hlower : 2 * L ≤ T := two_mul_L_le_of_critical_root hT_nonneg rootT
  have hupper : T ≤ 4 * L := critical_root_le_four_mul_L hL hT_nonneg rootT
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT1
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  have h2Lpos : (0 : ℝ) < 2 * L := mul_pos (by norm_num : (0 : ℝ) < 2) hLpos
  have hratio_pos : (0 : ℝ) < T / (2 * L) := div_pos hTpos h2Lpos
  have hratio_le_two : T / (2 * L) ≤ 2 := by
    rw [div_le_iff₀ h2Lpos]
    linarith
  have hlog_ratio : Real.log (T / (2 * L)) ≤ Real.log 2 :=
    (Real.log_le_log_iff hratio_pos (by positivity : (0 : ℝ) < 2)).mpr hratio_le_two
  have hlogT_minus_log2L : Real.log T - Real.log (2 * L) = Real.log (T / (2 * L)) := by
    rw [← Real.log_div hTpos.ne' h2Lpos.ne']
  linarith

end
end VPSP.R7CriticalNormalizerLogBoundsAtom

#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.criticalMellinMass_le_two_add_log
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_lower
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_upper
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_bounds
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.scalarEquation49K_critical_le_truncatedMellinMass_add_four_div
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_upper_sharp
#print axioms VPSP.R7CriticalNormalizerLogBoundsAtom.critical_normalizer_log_upper_tight
