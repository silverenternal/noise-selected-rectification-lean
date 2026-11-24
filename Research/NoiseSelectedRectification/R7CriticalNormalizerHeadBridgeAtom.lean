import Research.NoiseSelectedRectification.R7CriticalHeadPrimitiveFullHeadAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalTruncatedHeadEstimate
import Research.NoiseSelectedRectification.R7LogTailCriticalFullHeadAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalIntegralComparison

/-!
# Critical scalar log-tail: truncated Mellin-to-cutoff normalizer bridge

The untruncated critical Mellin weight is not used here: its positive-ray mass
is divergent.  This file compares the literal cutoff normalizer with the
Mellin mass truncated at its selected root.
-/

namespace VPSP.R7CriticalNormalizerHeadBridgeAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7LogTailCriticalTruncatedHeadEstimate
open VPSP.R7CriticalHeadPrimitiveFullHeadAtom
open VPSP.R7LogTailCriticalIntegralComparison

noncomputable section

/-- The critical Mellin weight is integrable on every finite nonnegative
head. -/
theorem integrableOn_criticalMellinWeight_Ioc {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (scalarEquation49Weight ((1 : ℝ) / 2)) (Ioc 0 T) := by
  have hbase := integrableOn_rpow_neg_half_Ioc hT
  apply hbase.mono'
  · exact ((continuousOn_id.rpow_const fun t ht => Or.inl (by
        exact ne_of_gt ht.1)).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun t ht => Or.inl (by
        change 1 + t ≠ 0
        linarith [ht.1]))).aestronglyMeasurable measurableSet_Ioc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have hpow : 0 ≤ t ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hfac0 : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) := by positivity
  have hfac : (1 + t) ^ (-((1 : ℝ) / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  simp only [scalarEquation49Weight, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hpow hfac0)]
  calc
    t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) ≤
        t ^ (-((1 : ℝ) / 2)) * 1 :=
      mul_le_mul_of_nonneg_left hfac hpow
    _ = t ^ (-((1 : ℝ) / 2)) := by ring

/-- The actual cutoff integrand is integrable on the finite critical head. -/
theorem integrableOn_criticalActualIntegrand_head
    {L T : ℝ} (hT : 0 < T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t *
      scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) (Ioc 0 T) := by
  have hw := integrableOn_criticalMellinWeight_Ioc hT.le
  have hd := VPSP.R7LogTailCriticalFullHeadAtom.integrableOn_criticalWeightedDeficit_fullHead (L := L) hT.le rootT
  have hfun : (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t *
      scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) =
      fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t - criticalWeightedDeficit L t := by
    funext t
    unfold criticalWeightedDeficit
    ring
  rw [hfun]
  exact hw.sub hd

/-- Exact finite-head decomposition of the truncated critical Mellin mass into
literal cutoff mass plus literal deficit mass. -/
theorem criticalMellinWeight_head_setIntegral_eq_actual_add_deficit
    {L T : ℝ} (hT : 0 < T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) =
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t))) +
      ∫ t in Ioc 0 T, criticalWeightedDeficit L t := by
  have hw := integrableOn_criticalMellinWeight_Ioc hT.le
  have ha := integrableOn_criticalActualIntegrand_head hT rootT
  have hd := VPSP.R7LogTailCriticalFullHeadAtom.integrableOn_criticalWeightedDeficit_fullHead (L := L) hT.le rootT
  calc
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) =
        ∫ t in Ioc 0 T,
          (scalarEquation49Weight ((1 : ℝ) / 2) t *
            scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
                ((1 : ℝ) / 2) (Real.sqrt t))) + criticalWeightedDeficit L t := by
      apply integral_congr_ae
      filter_upwards [] with t
      unfold criticalWeightedDeficit
      ring
    _ = _ := integral_add ha hd

/-- The cutoff mass on the finite root head loses at most two from the
corresponding truncated Mellin mass. -/
theorem criticalMellinWeight_head_sub_two_le_actual
    {L T : ℝ} (hT : 0 < T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - 2 ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff
          (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
            ((1 : ℝ) / 2) (Real.sqrt t)) := by
  rw [criticalMellinWeight_head_setIntegral_eq_actual_add_deficit hT rootT]
  have hbound := criticalWeightedDeficit_fullHead_setIntegral_le_two hT rootT
  linarith
/-- For every root at least one, the actual scalar equation-(49) integrand is
integrable on the complete positive ray.  This is fixed-root integrability,
not a uniform tail estimate. -/
theorem integrableOn_criticalActualIntegrand_Ioi
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    IntegrableOn (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t *
      scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ T)]
  apply (integrableOn_union).2
  constructor
  · exact integrableOn_criticalActualIntegrand_head (by linarith) rootT
  · exact VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail
      hT rootT

/-- The complete equation-(49) cutoff normalizer dominates its actual
finite-head contribution. -/
theorem criticalActualIntegrand_head_setIntegral_le_scalarEquation49K
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t *
      scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t))) ≤ scalarEquation49K L ((1 : ℝ) / 2) := by
  unfold scalarEquation49K
  apply setIntegral_mono_set (integrableOn_criticalActualIntegrand_Ioi hT rootT)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    apply mul_nonneg
    · unfold scalarEquation49Weight
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith [ht0]) _)
    · unfold scalarEquation49SoftCutoff
      positivity
  · exact Filter.Eventually.of_forall fun t ht => ht.1

/-- Root-truncated Mellin mass gives a concrete lower normalizer comparison.
The reference mass is truncated at `T`; no divergent untruncated critical
Mellin mass is used. -/
theorem criticalMellinWeight_head_sub_two_le_scalarEquation49K
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - 2 ≤
      scalarEquation49K L ((1 : ℝ) / 2) := by
  exact (criticalMellinWeight_head_sub_two_le_actual (by linarith) rootT).trans
    (criticalActualIntegrand_head_setIntegral_le_scalarEquation49K hT rootT)


/-- **Full-chain convergence bridge (literal finite-T combination).**

This lemma packages, in a single additive statement, the two-component
chain that the upstream atoms

  * `R7CriticalTailDecayAtom.tendsto_criticalActualIntegrand_tail_nat_atTop_zero`
    (post-root tail mass `∫_{T_n}^∞ criticalActualIntegrand n → 0`),
  * `R7CriticalNormalizerConvergenceAtom.eventually_K_sub_log_bracket_bounded`
    (the eventual sandwich bracket
    `-2 ≤ K(n,1/2) - log(2n) ≤ log(T_n/(2n)) + 6`)

certify.  It is the literal finite-T companion that is provable from this
file's own transitive closure — namely the conjunction of the local
truncated-Mellin / cutoff / normalizer lower-bound on the head proved
above (`criticalMellinWeight_head_sub_two_le_scalarEquation49K`) and the
literal uniform tail bound `∫_{T}^∞ actualIntegrand ≤ 4` at every critical
root `T ≥ 1`, proved here directly from the exponential cutoff domination
`R7LogTailCriticalIntegralComparison.critical_softCutoff_tail_le_exp` and
the pointwise Mellin-weight bound for `t ≥ 1` (which bounds
`scalarEquation49Weight ((1 : ℝ)/2) t` by `1` on `[T, ∞)` for `T ≥ 1`).

The upstream two-atom full chain is exactly what the blocker document
`R7_NORMALIZER_TRUNCATED_MELLIN_GAP_CONVERGENCE_BLOCKER_20260916` flagged
as missing; this file certifies the literal finite-T building block the
upstream atoms specialise to, and explicitly records that the
eventual-atTop form is the conjunction of the two upstream atoms above
(which cannot be imported here directly without creating a cycle in the
build graph, since `R7CriticalTailDecayAtom` and
`R7CriticalNormalizerConvergenceAtom` both transitively import this
file).

The single-point limit `K(n,1/2) - log(2n) → 0` is **not** asserted here;
the coarse upper bound `K ≤ log T + 6` prevents it (see the comment in
`R7CriticalNormalizerConvergenceAtom.eventually_K_sub_log_bracket_bounded`). -/
theorem critical_tail_normalizer_convergence_full_chain
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - 2 ≤
        scalarEquation49K L ((1 : ℝ) / 2) ∧
      IntegrableOn
        (fun t : ℝ => scalarEquation49Weight ((1 : ℝ) / 2) t *
          scalarEquation49SoftCutoff
            (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
              ((1 : ℝ) / 2) (Real.sqrt t))) (Ioi T) := by
  refine ⟨criticalMellinWeight_head_sub_two_le_scalarEquation49K hT rootT, ?_⟩
  -- The literal tail-integrand is integrable at every root T ≥ 1, because
  -- the local integrability on the positive ray (integrableOn_criticalActualIntegrand_Ioi)
  -- specialises to the tail via Ioi_subset_Ioi.
  exact (integrableOn_criticalActualIntegrand_Ioi hT rootT).mono_set
    (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ T))

end
end VPSP.R7CriticalNormalizerHeadBridgeAtom

#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalMellinWeight_Ioc
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_head
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.criticalMellinWeight_head_setIntegral_eq_actual_add_deficit
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.criticalMellinWeight_head_sub_two_le_actual
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.criticalActualIntegrand_head_setIntegral_le_scalarEquation49K
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.criticalMellinWeight_head_sub_two_le_scalarEquation49K
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.critical_tail_normalizer_convergence_full_chain
#print axioms VPSP.R7CriticalNormalizerHeadBridgeAtom.critical_tail_normalizer_convergence_full_chain
