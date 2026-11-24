import Research.NoiseSelectedRectification.R7MovingHeadFullDeficitDecay20260918
import Research.NoiseSelectedRectification.R7MovingHeadDeficitConditionalLimit
import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom

namespace VPSP.R7MovingHeadExactNormalizerLimit20260918

open Filter MeasureTheory Set Topology
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailCriticalFullHeadAtom
open VPSP.R7LogTailCriticalUniformHeadKernelIntegrableAtom
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7MovingHeadFullDeficitDecay20260918
open VPSP.R7MovingHeadDeficitConditionalLimit

noncomputable section

theorem tendsto_scalarEquation49K_sub_log_cutoff_of_critical_roots
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hT_one : ∀ n, 1 ≤ T n)
    (hT_atTop : Tendsto T atTop atTop)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) - Real.log (T n))
      atTop (𝓝 (Real.log 4)) := by
  have hdef : Tendsto (fun n : ℕ =>
      ∫ t in Ioc 0 (T n),
        scalarEquation49Weight ((1 : ℝ) / 2) t *
          (1 - scalarEquation49SoftCutoff
            (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
              (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t)))) atTop (𝓝 0) := by
    have hm := tendsto_movingHeadDeficit_nat_root_zero T hT_nonneg hT_atTop hroot
    exact hm.congr' (Filter.Eventually.of_forall (fun n => by
      unfold VPSP.R7MovingHeadDeficitSplitCriterion20260918.movingHeadDeficit at hm
      apply integral_congr_ae
      filter_upwards [] with t
      rfl))
  have herr : Tendsto (fun n : ℕ =>
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 (T n), scalarEquation49Weight ((1 : ℝ) / 2) t) +
        (∫ t in Ioc 0 (T n),
          scalarEquation49Weight ((1 : ℝ) / 2) t *
            (1 - scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
                (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t)))) )
      atTop (𝓝 0) := by
    have htail := tendsto_criticalActualIntegrand_tail_nat_atTop_zero T
      hT_nonneg hroot
    apply htail.congr'
    filter_upwards [] with n
    have hrootn := hroot n
    have hhead : IntegrableOn (criticalActualIntegrand (n : ℝ)) (Ioc 0 (T n)) :=
      (integrableOn_criticalActualIntegrand_Ioi (hT_one n) hrootn).mono_set
        (fun t ht => ht.1)
    have htailInt : IntegrableOn (criticalActualIntegrand (n : ℝ)) (Ioi (T n)) :=
      (integrableOn_criticalActualIntegrand_Ioi (hT_one n) hrootn).mono_set
        (Ioi_subset_Ioi (by linarith [hT_one n]))
    have hwhole := integrableOn_criticalActualIntegrand_Ioi (hT_one n) hrootn
    have hsplit : Ioc 0 (T n) ∪ Ioi (T n) = Ioi (0 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi (by linarith [hT_one n])
    have hK : scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) =
        (∫ t in Ioc 0 (T n), VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand (n : ℝ) t) +
          ∫ t in Ioi (T n), VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand (n : ℝ) t := by
      change (∫ t in Ioi (0 : ℝ),
        VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand (n : ℝ) t) = _
      rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hhead htailInt]
    have hdecomp := criticalMellinWeight_head_setIntegral_eq_actual_add_deficit
      (L := (n : ℝ)) (T := T n) (by linarith [hT_one n]) hrootn
    have hhead_eq :
        (∫ t in Ioc 0 (T n),
          VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand (n : ℝ) t) =
        ∫ t in Ioc 0 (T n),
          scalarEquation49Weight ((1 : ℝ) / 2) t *
            scalarEquation49SoftCutoff
              (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
                (n : ℝ) ((1 : ℝ) / 2) (Real.sqrt t)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rfl
    rw [hhead_eq] at hK
    unfold criticalWeightedDeficit at hdecomp
    rw [hK, hdecomp]
    ring
  simpa using (tendsto_normalizer_sub_log_root_of_deficit T 0
    hT_one hT_atTop hdef herr)

end
end VPSP.R7MovingHeadExactNormalizerLimit20260918

#print axioms VPSP.R7MovingHeadExactNormalizerLimit20260918.tendsto_scalarEquation49K_sub_log_cutoff_of_critical_roots
