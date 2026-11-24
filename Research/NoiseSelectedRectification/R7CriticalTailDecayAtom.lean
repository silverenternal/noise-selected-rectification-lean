import Research.NoiseSelectedRectification.R7CriticalUniformTailMassAtom
import Research.NoiseSelectedRectification.R7CriticalMellinUpperAtom

/-!
# Critical scalar log-tail: decaying actual tail bound

At a literal critical root, the actual equation-(49) tail has mass at most
`4 / T`.  This strengthens the earlier uniform tail bound and is a direct
input for selected-root tail vanishing once the root scale tends to infinity.
-/

namespace VPSP.R7CriticalTailDecayAtom

open MeasureTheory Set Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalMellinUpperAtom

noncomputable section

/-- Beyond a critical root `T ≥ 1`, the actual integrand gains the decay
factor `T⁻¹` in addition to the translated exponential tail. -/
theorem criticalActualIntegrand_tail_le_inv_mul_exp {L T t : ℝ} (hT : 1 ≤ T)
    (ht : t ∈ Ioi T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    criticalActualIntegrand L t ≤ T⁻¹ * Real.exp (-(t - T) / 4) := by
  have htT : T ≤ t := ht.le
  have htone : 1 ≤ t := le_trans hT htT
  have htail := criticalActualIntegrand_tail_le_exp hT ht rootT
  have hweight := criticalMellinWeight_le_inv htone
  have hweight_nonneg : 0 ≤ scalarEquation49Weight ((1 : ℝ) / 2) t := by
    unfold scalarEquation49Weight
    positivity
  have hcut_nonneg : 0 ≤ scalarEquation49SoftCutoff
      (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
        ((1 : ℝ) / 2) (Real.sqrt t)) := by
    unfold scalarEquation49SoftCutoff
    positivity
  have hinv : t⁻¹ ≤ T⁻¹ := by exact inv_anti₀ (by linarith) htT
  have hcut := VPSP.R7LogTailCriticalIntegralComparison.critical_softCutoff_tail_le_exp
    hT htT rootT
  have hactual : criticalActualIntegrand L t ≤
      scalarEquation49Weight ((1 : ℝ) / 2) t * Real.exp (-(t - T) / 4) := by
    unfold criticalActualIntegrand
    exact mul_le_mul_of_nonneg_left hcut hweight_nonneg
  calc
    criticalActualIntegrand L t ≤
        scalarEquation49Weight ((1 : ℝ) / 2) t * Real.exp (-(t - T) / 4) := hactual
    _ ≤ t⁻¹ * Real.exp (-(t - T) / 4) :=
      mul_le_mul_of_nonneg_right hweight (Real.exp_nonneg _)
    _ ≤ T⁻¹ * Real.exp (-(t - T) / 4) :=
      mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)

/-- The actual tail mass at a root is at most `4 / T`. -/
theorem criticalActualIntegrand_tail_setIntegral_le_four_div {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4 / T := by
  have hint : IntegrableOn (criticalActualIntegrand L) (Ioi T) := by
    unfold criticalActualIntegrand
    exact (VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi hT rootT).mono_set
      (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ T))
  have hmajor : IntegrableOn (fun t : ℝ => T⁻¹ * Real.exp (-(t - T) / 4)) (Ioi T) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(t - T) / 4)) (Ioi T) := by
      rw [show (fun t : ℝ => Real.exp (-(t - T) / 4)) =
        fun t : ℝ => Real.exp (T / 4) * Real.exp (-((1 : ℝ) / 4) * t) by
          funext t
          rw [show -(t - T) / 4 = T / 4 + (-((1 : ℝ) / 4) * t) by ring, Real.exp_add]]
      exact (integrableOn_exp_mul_Ioi (by norm_num : -((1 : ℝ) / 4) < 0) T).const_mul _
    exact hexp.const_mul _
  calc
    (∫ t in Ioi T, criticalActualIntegrand L t) ≤
        ∫ t in Ioi T, T⁻¹ * Real.exp (-(t - T) / 4) := by
      apply integral_mono_ae hint hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact criticalActualIntegrand_tail_le_inv_mul_exp hT ht rootT
    _ = T⁻¹ * 4 := by rw [MeasureTheory.integral_const_mul, setIntegral_exp_neg_sub_div_four_Ioi]
    _ = 4 / T := by field_simp

/-- Along any selected nonnegative critical roots at natural cutoffs, the
actual post-root tail mass tends to zero.  This establishes the tail half of
the normalizer--truncated-Mellin gap convergence interface. -/
theorem tendsto_criticalActualIntegrand_tail_nat_atTop_zero
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t)
      atTop (nhds 0) := by
  have hupper : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hroot_lower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
    have hT_one : 1 ≤ T n := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact (criticalActualIntegrand_tail_le_exp hT_one ht (hroot n)).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hroot_lower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
      (hT n) (hroot n)
    have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hT_one : 1 ≤ T n := by linarith
    calc
      (∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t) ≤ 4 / T n :=
        criticalActualIntegrand_tail_setIntegral_le_four_div hT_one (hroot n)
      _ ≤ 2 / (n : ℝ) := by
        apply (div_le_div_iff₀ (by linarith) hn').2
        nlinarith

/-- At a literal critical root `T ≥ 1`, the cutoff normalizer
`scalarEquation49K L (1/2)` is bounded by the *head* (the truncated Mellin
mass on `[0, T]`) plus the *decayed tail* (`≤ 4 / T`).  This is the
additive combination of the head upper bound
`criticalActualIntegrand_head_setIntegral_le_criticalMellinMass` (which
upper-bounds the actual head by the truncated Mellin mass) with the
literal `T⁻¹` decay at the root
`criticalActualIntegrand_tail_setIntegral_le_four_div` (which upper-bounds
the tail by `4 / T`).

It is the literal finite-`T` companion to the asymptotic statement
`K(L, 1/2) = log(2L) + log 4 + O(1)` (whose `log 4` constant is supplied
by `R7CriticalMellinExactConstantAtom.criticalMellinLogRemainder_integral_eq_log_four`),
and is proved here directly from the existing transitive closure of this
file. -/
theorem critical_tail_decay_with_mellin_head_decomposition
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) ≤
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) + 4 / T := by
  -- Start from the upstream constant-4 bound: K ≤ head + 4.
  have hbound :=
    scalarEquation49K_critical_le_truncatedMellinMass_add_four hT rootT
  -- Strengthen tail bound 4 to 4 / T via the trivial `4 / T ≤ 4` for T ≥ 1.
  -- The upstream lemma's decomposition is K ≤ head + 4 (not K = head + 4),
  -- so we instead replay the decomposition from scratch using the sharper tail.
  -- First establish `4 ≤ head_bound + 4/T` is NOT what we want; instead we
  -- use the head/tail additive equality of K = head + tail.
  -- Re-derive K as the head + tail sum.
  have hK_eq : scalarEquation49K L ((1 : ℝ) / 2) =
      ∫ t in Ioi (0 : ℝ), criticalActualIntegrand L t := rfl
  rw [hK_eq]
  have hset : Ioc 0 T ∪ Ioi T = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have hall : IntegrableOn (criticalActualIntegrand L) (Ioi 0) := by
    unfold criticalActualIntegrand
    exact (VPSP.R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi
      hT rootT)
  have hhead : IntegrableOn (criticalActualIntegrand L) (Ioc 0 T) :=
    hall.mono_set (fun t ht => ht.1)
  have htail : IntegrableOn (criticalActualIntegrand L) (Ioi T) :=
    hall.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ T))
  rw [show ∫ t in Ioi (0 : ℝ), criticalActualIntegrand L t =
      ∫ t in Ioc 0 T ∪ Ioi T, criticalActualIntegrand L t from by rw [hset]]
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hhead htail]
  -- Apply the head bound (head ≤ truncated Mellin mass) and tail bound
  -- (tail ≤ 4/T from this file).
  have hhead_le :
      (∫ t in Ioc 0 T, criticalActualIntegrand L t) ≤
        ∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t :=
    criticalActualIntegrand_head_setIntegral_le_criticalMellinMass hT rootT
  have htail_le :
      (∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4 / T :=
    criticalActualIntegrand_tail_setIntegral_le_four_div hT rootT
  exact add_le_add hhead_le htail_le

end
end VPSP.R7CriticalTailDecayAtom

#print axioms VPSP.R7CriticalTailDecayAtom.criticalActualIntegrand_tail_le_inv_mul_exp
#print axioms VPSP.R7CriticalTailDecayAtom.criticalActualIntegrand_tail_setIntegral_le_four_div
#print axioms VPSP.R7CriticalTailDecayAtom.tendsto_criticalActualIntegrand_tail_nat_atTop_zero
#print axioms VPSP.R7CriticalTailDecayAtom.critical_tail_decay_with_mellin_head_decomposition

namespace VPSP.R7CriticalTailDecayAtom
open MeasureTheory Set Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- The normalizer--truncated-Mellin gap has a sharp one-sided finite-root
bound: the actual tail contributes at most `4/T`, while the head deficit is
nonnegative.  This improves the previous coarse upper bound by replacing the
constant `4` with the decaying factor `4/T`. -/
theorem critical_normalizer_sub_truncatedMellin_le_four_div
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ 4 / T := by
  have h := critical_tail_decay_with_mellin_head_decomposition hT rootT
  linarith

/-- Along any selected nonnegative critical-root sequence at natural cutoffs,
the normalizer--truncated-Mellin gap is eventually bounded above by `2/n`.
This is the quantitative one-sided convergence half available without a
limit theorem for the head deficit. -/
theorem eventually_selected_normalizer_sub_truncatedMellin_le_two_div_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n : ℕ in atTop,
      scalarEquation49K (n : ℝ) ((1 : ℝ) / 2) -
          (∫ t in Ioc 0 (T n), scalarEquation49Weight ((1 : ℝ) / 2) t) ≤
        2 / (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot_lower := VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
    (hT n) (hroot n)
  have hT_one : 1 ≤ T n := by
    linarith
  have hgap := critical_normalizer_sub_truncatedMellin_le_four_div hT_one (hroot n)
  have hnpos : (0 : ℝ) < n := by positivity
  have hTpos : (0 : ℝ) < T n := lt_of_lt_of_le (by norm_num) hT_one
  have hdiv : 4 / T n ≤ 2 / (n : ℝ) := by
    apply (div_le_div_iff₀ hTpos hnpos).2
    nlinarith
  exact hgap.trans hdiv

end
end VPSP.R7CriticalTailDecayAtom

#print axioms VPSP.R7CriticalTailDecayAtom.critical_normalizer_sub_truncatedMellin_le_four_div
#print axioms VPSP.R7CriticalTailDecayAtom.eventually_selected_normalizer_sub_truncatedMellin_le_two_div_nat
