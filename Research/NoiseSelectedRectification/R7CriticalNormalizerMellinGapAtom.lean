import Research.NoiseSelectedRectification.R7CriticalUniformTailMassAtom
import Research.NoiseSelectedRectification.R7CriticalMellinSharpLowerAtom
import Research.NoiseSelectedRectification.R7CriticalMellinTruncationUpperAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalLinearUpperAtom

/-!
# Critical scalar log-tail: bounded normalizer--truncated-Mellin gap

This records the strongest comparison justified by the current head-deficit
and tail estimates.  It does not assert convergence of the gap.
-/
namespace VPSP.R7CriticalNormalizerMellinGapAtom
open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalNormalizerHeadBridgeAtom
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalMellinSharpLowerAtom
open VPSP.R7CriticalMellinTruncationUpperAtom
open VPSP.R7LogTailCriticalRootGrowthAtom
open VPSP.R7LogTailCriticalLinearUpperAtom
noncomputable section

theorem critical_normalizer_sub_truncatedMellin_mem_Icc
    {L T : ℝ} (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ∈ Icc (-2) 4 := by
  constructor
  · linarith [criticalMellinWeight_head_sub_two_le_scalarEquation49K hT rootT]
  · linarith [scalarEquation49K_critical_le_truncatedMellinMass_add_four hT rootT]
end

/-- Tighter, log-4-aware bracket on `K(L,1/2) - log(2L)` obtained by
isolating the sharp Mellin-exact constant `log 4` as a separate term.

Decomposing the gap at any literal critical root `T ≥ 1` with `L ≥ 1`:
```
  K(L,1/2) - log(2L) - log 4
    = (K - M_T) + (M_T - log T) + (log T - log(2L)) - log 4,
```
where `M_T = ∫_{0}^{T} scalarEquation49Weight (1/2) t`.  Using
* the sharp bracket `K - M_T ∈ [-2, 4]` (`critical_normalizer_sub_truncatedMellin_mem_Icc`),
* the finite head-bracket `0 ≤ M_T - log T ≤ 2` (`log_le_criticalMellinMass`
  combined with `criticalMellinMass_le_two_add_log`),
* the root-bracket `log 1 ≤ log T - log(2L) ≤ log 2` (from
  `two_mul_L_le_of_critical_root` and `critical_root_le_four_mul_L`),
gives the explicit constant bracket
```
  K(L,1/2) - log(2L) - log 4 ∈ Icc (-(2 + log 4)) (6 - log 2).
```
The lower bound `-(2 + log 4)` refines the bare `K - log(2L) ≥ -2`
because it strips the sharp `log 4` Mellin tail explicitly.  The upper
bound `6 - log 2` is `≈ 5.31`, narrower than the original `log 2 + 4 ≈ 4.69`
on `K - log(2L)` after subtracting `log 4` because the `M_T - log T ≤ 2`
finite envelope absorbs the `log 4` contribution.  This is the
log-4-refined form of `critical_normalizer_log_cutoff_scale_bounds`. -/
theorem critical_normalizer_mellin_gap_with_log4_constant
    {L T : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T)
    (rootT : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    scalarEquation49K L ((1 : ℝ) / 2) - Real.log (2 * L) - Real.log 4 ∈
      Icc (-(2 + Real.log 4)) (6 + Real.log 2 - Real.log 4) := by
  obtain ⟨hK_minus_M_lower, hK_minus_M_upper⟩ :
      scalarEquation49K L ((1 : ℝ) / 2) -
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ∈ Icc (-2) 4 :=
    critical_normalizer_sub_truncatedMellin_mem_Icc hT rootT
  -- Finite head-bracket on the truncated Mellin mass relative to log T.
  have hM_lower : (0 : ℝ) ≤
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log T :=
    sub_nonneg.mpr (log_le_criticalMellinMass hT)
  have hM_upper :
      (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) - Real.log T ≤ 2 :=
    sub_le_iff_le_add.mpr (criticalMellinMass_le_two_add_log hT)
  -- Root-bracket: 2 L ≤ T ≤ 4 L for L ≥ 1 and a critical root T.
  have hT_nonneg : (0 : ℝ) ≤ T := by linarith
  have hlower_root : 2 * L ≤ T := two_mul_L_le_of_critical_root hT_nonneg rootT
  have hupper_root : T ≤ 4 * L := critical_root_le_four_mul_L hL hT_nonneg rootT
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  have h2Lpos : (0 : ℝ) < 2 * L := mul_pos (by norm_num : (0 : ℝ) < 2) hLpos
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT
  have h4Lpos : (0 : ℝ) < 4 * L := mul_pos (by norm_num : (0 : ℝ) < 4) hLpos
  have hlog_lower : Real.log (2 * L) ≤ Real.log T :=
    Real.strictMonoOn_log.monotoneOn h2Lpos hTpos hlower_root
  have hlog_upper : Real.log T ≤ Real.log (4 * L) :=
    Real.strictMonoOn_log.monotoneOn hTpos h4Lpos hupper_root
  have hlog_ratio_lower : (0 : ℝ) ≤ Real.log T - Real.log (2 * L) :=
    sub_nonneg.mpr hlog_lower
  have hlog_ratio_upper : Real.log T - Real.log (2 * L) ≤ Real.log 2 := by
    have hT_div_le_2 : T / (2 * L) ≤ 2 := by
      rw [div_le_iff₀ h2Lpos]
      linarith
    have hT_div_pos : (0 : ℝ) < T / (2 * L) := div_pos hTpos h2Lpos
    have hlog_diff : Real.log T - Real.log (2 * L) = Real.log (T / (2 * L)) := by
      rw [← Real.log_div hTpos.ne' h2Lpos.ne']
    rw [hlog_diff]
    exact (Real.log_le_log_iff hT_div_pos (by positivity : (0 : ℝ) < 2)).mpr hT_div_le_2
  -- Assemble the bracket.
  refine ⟨?_, ?_⟩
  · -- Lower bound:
    -- K - log(2L) - log 4 = (K - M_T) + (M_T - log T) + (log T - log(2L)) - log 4
    --                  ≥ -2 + 0 + 0 - log 4.
    have hK_lower : -2 ≤
        scalarEquation49K L ((1 : ℝ) / 2) -
          (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) := hK_minus_M_lower
    linarith
  · -- Upper bound:
    -- K - log(2L) - log 4
    --   = (K - M_T) + (M_T - log T) + (log T - log(2L)) - log 4
    --   ≤ 4 + 2 + log 2 - log 4
    --   = 6 + log 2 - log 4
    --   = 6 - log(4/2)
    --   = 6 - log 2.
    have hK_upper :
        scalarEquation49K L ((1 : ℝ) / 2) -
          (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ 4 :=
      hK_minus_M_upper
    -- Add hM_upper (≤ 2), hlog_ratio_upper (≤ log 2), and subtract log 4.
    have hstep1 :
        scalarEquation49K L ((1 : ℝ) / 2) - Real.log (2 * L) ≤
          (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) + 4 -
            Real.log (2 * L) := by
      -- From `K - M_T ≤ 4`, add `M_T - log(2L)` to both sides.
      have hle : scalarEquation49K L ((1 : ℝ) / 2) -
            (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) ≤ 4 := hK_upper
      linarith
    have hstep2 :
        (∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) + 4 -
            Real.log (2 * L) =
          4 + ((∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) -
            Real.log T) + (Real.log T - Real.log (2 * L)) := by
      ring
    have hstep3 :
        4 + ((∫ t in Ioc 0 T, scalarEquation49Weight ((1 : ℝ) / 2) t) -
            Real.log T) + (Real.log T - Real.log (2 * L)) ≤
          4 + 2 + Real.log 2 := by linarith
    have hstep4 :
        4 + 2 + Real.log 2 - Real.log 4 = 6 + Real.log 2 - Real.log 4 := by
      ring
    linarith
end VPSP.R7CriticalNormalizerMellinGapAtom
#print axioms VPSP.R7CriticalNormalizerMellinGapAtom.critical_normalizer_sub_truncatedMellin_mem_Icc
#print axioms VPSP.R7CriticalNormalizerMellinGapAtom.critical_normalizer_mellin_gap_with_log4_constant
