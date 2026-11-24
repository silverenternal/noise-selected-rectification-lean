import Research.NoiseSelectedRectification.R7CriticalNormalizerHeadBridgeAtom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Critical scalar log-tail: uniform tail mass

The actual critical equation-(49) integrand has uniformly bounded mass after
any literal root at least one.  The final comparison keeps the head as its
literal truncated Mellin mass and makes no asymptotic claim.
-/

namespace VPSP.R7CriticalUniformTailMassAtom

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailCriticalIntegralComparison
open VPSP.R7LogTailCriticalSoftCutoffAtom
open VPSP.R7MatrixSoftCutoffLeanAtom
open VPSP.R7CriticalNormalizerHeadBridgeAtom

noncomputable section

/-- Literal critical equation-(49) integrand. -/
def criticalActualIntegrand (L : ℝ) (t : ℝ) : ℝ :=
  scalarEquation49Weight ((1 : ℝ) / 2) t *
    scalarEquation49SoftCutoff (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t))

/-- Beyond a root at least one, the actual integrand is bounded by the
translated exponential tail. -/
theorem criticalActualIntegrand_tail_le_exp {L T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Ioi T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    0 ≤ criticalActualIntegrand L t ∧
      criticalActualIntegrand L t ≤ Real.exp (-(t - T) / 4) := by
  have htT : T ≤ t := ht.le
  have htone : 1 ≤ t := le_trans hT htT
  have hweight0 : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  have hweight : scalarEquation49Weight ((1 : ℝ) / 2) t ≤ 1 := by
    unfold scalarEquation49Weight
    have ha : t ^ (-((1 : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos htone (by norm_num)
    have hb : (1 + t) ^ (-((1 : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hna : 0 ≤ t ^ (-((1 : ℝ) / 2)) := by positivity
    have hnb : 0 ≤ (1 + t) ^ (-((1 : ℝ) / 2)) := by positivity
    calc
      t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ) / 2)) ≤
          1 * (1 + t) ^ (-((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right ha hnb
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hb zero_le_one
      _ = 1 := by ring
  have hcut0 : 0 ≤ scalarEquation49SoftCutoff
      (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t)) := by
    unfold scalarEquation49SoftCutoff
    positivity
  have hcut := critical_softCutoff_tail_le_exp hT htT rootT
  unfold criticalActualIntegrand
  refine ⟨mul_nonneg hweight0 hcut0, ?_⟩
  calc
    scalarEquation49Weight ((1 : ℝ) / 2) t *
        scalarEquation49SoftCutoff (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t)) ≤
      1 * scalarEquation49SoftCutoff (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t)) :=
        mul_le_mul_of_nonneg_right hweight hcut0
    _ ≤ 1 * Real.exp (-(t - T) / 4) := mul_le_mul_of_nonneg_left hcut zero_le_one
    _ = Real.exp (-(t - T) / 4) := by ring

/-- Exact elementary mass of the translated exponential tail. -/
theorem setIntegral_exp_neg_sub_div_four_Ioi (T : ℝ) :
    (∫ t in Ioi T, Real.exp (-(t - T) / 4)) = 4 := by
  have hfun : (fun t : ℝ => Real.exp (-(t - T) / 4)) =
      fun t : ℝ => Real.exp (T / 4) * Real.exp (-((1 : ℝ) / 4) * t) := by
    funext t
    rw [show -(t - T) / 4 = T / 4 + (-((1 : ℝ) / 4) * t) by ring, Real.exp_add]
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -((1 : ℝ) / 4) < 0)]
  have hexp : Real.exp (T / 4) * Real.exp (-((1 : ℝ) / 4) * T) = 1 := by
    rw [← Real.exp_add]
    have hz : T / 4 + (-((1 : ℝ) / 4) * T) = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [show -Real.exp (-((1 : ℝ) / 4) * T) / (-((1 : ℝ) / 4)) =
      4 * Real.exp (-((1 : ℝ) / 4) * T) by ring]
  nlinarith

/-- The actual critical tail has uniformly bounded mass. -/
theorem criticalActualIntegrand_tail_setIntegral_le_four {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4 := by
  have hint : IntegrableOn (criticalActualIntegrand L) (Ioi T) := by
    unfold criticalActualIntegrand
    exact integrableOn_critical_scalarEquation49_tail hT rootT
  have hmajor : IntegrableOn (fun t : ℝ => Real.exp (-(t - T) / 4)) (Ioi T) := by
    rw [show (fun t : ℝ => Real.exp (-(t - T) / 4)) =
      fun t : ℝ => Real.exp (T / 4) * Real.exp (-((1 : ℝ) / 4) * t) by
        funext t; rw [show -(t-T)/4 = T/4 + (-((1:ℝ)/4)*t) by ring, Real.exp_add]]
    exact (integrableOn_exp_mul_Ioi (by norm_num : -((1 : ℝ) / 4) < 0) T).const_mul _
  calc
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤
        ∫ t in Ioi T, Real.exp (-(t - T) / 4) := by
      apply integral_mono_ae hint hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (criticalActualIntegrand_tail_le_exp hT ht rootT).2
    _ = 4 := setIntegral_exp_neg_sub_div_four_Ioi T


/-- The actual finite head is bounded by the corresponding truncated Mellin
mass. -/
theorem criticalActualIntegrand_head_setIntegral_le_criticalMellinMass
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioc 0 T, criticalActualIntegrand L t) ≤
      ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t := by
  have ha : IntegrableOn (criticalActualIntegrand L) (Ioc 0 T) := by
    unfold criticalActualIntegrand
    exact integrableOn_criticalActualIntegrand_head (by linarith) rootT
  have hw := integrableOn_criticalMellinWeight_Ioc (by linarith : 0 ≤ T)
  apply integral_mono_ae ha hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hw0 : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ 1 + t) _)
  have hcut0 : 0 ≤ scalarEquation49SoftCutoff
      (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t)) := by
    unfold scalarEquation49SoftCutoff
    positivity
  have hcut : scalarEquation49SoftCutoff
      (scalarLogTailPhase L ((1 : ℝ) / 2) (Real.sqrt t)) ≤ 1 := by
    rw [scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one]
    exact spectralSoftCutoff_le_one (by norm_num)
  unfold criticalActualIntegrand
  nlinarith [mul_le_mul_of_nonneg_left hcut hw0]

/-- The full critical cutoff normalizer is bounded by the root-truncated
Mellin mass plus the uniform tail constant four. -/
theorem scalarEquation49K_critical_le_truncatedMellinMass_add_four
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) ≤
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) + 4 := by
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
    (criticalActualIntegrand_tail_setIntegral_le_four hT rootT)

end
end VPSP.R7CriticalUniformTailMassAtom

#print axioms VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand_tail_le_exp
#print axioms VPSP.R7CriticalUniformTailMassAtom.setIntegral_exp_neg_sub_div_four_Ioi
#print axioms VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand_tail_setIntegral_le_four
#print axioms VPSP.R7CriticalUniformTailMassAtom.criticalActualIntegrand_head_setIntegral_le_criticalMellinMass
#print axioms VPSP.R7CriticalUniformTailMassAtom.scalarEquation49K_critical_le_truncatedMellinMass_add_four
