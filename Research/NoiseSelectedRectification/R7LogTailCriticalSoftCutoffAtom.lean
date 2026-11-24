import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer
import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms
import Research.NoiseSelectedRectification.R7MatrixSoftCutoffLeanAtom

/-!
# Critical scalar log-tail: root-oriented soft-cutoff bounds

This module supplies the pointwise analytic input for the critical (`d=1`,
`beta=1/2`) comparison in manuscript equation (51).  It deliberately stops
before integrating the bounds: an `O(1)` comparison for `K` still requires
improper-integral estimates after the root split.
-/

namespace VPSP.R7LogTailCriticalSoftCutoffAtom

open Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7MatrixSoftCutoffLeanAtom

noncomputable section

/-- The positive-phase cutoff in equation (49) is the unit spectral cutoff. -/
theorem scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one (s : ℝ) :
    scalarEquation49SoftCutoff s = spectralSoftCutoff s 1 := by
  unfold scalarEquation49SoftCutoff spectralSoftCutoff
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + Real.exp s), Real.sqrt_eq_rpow]
  norm_num

/-- Exact agreement of the `t`-phase in equation (49) with the root-calculus
phase specialized to `d=1`. -/
theorem equation49_phase_sqrt_eq_rootPhase (L t : ℝ) (ht : 0 ≤ t) :
    VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
        (Real.sqrt t) =
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L ((1 : ℝ) / 2) t := by
  unfold VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase
    VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
  rw [Real.sq_sqrt]
  · ring
  · exact ht

/-- Below a critical cutoff root, the phase used in the equation-(49)
soft cutoff is nonpositive. -/
theorem equation49_phase_nonpos_below_critical_root
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
      (Real.sqrt t) ≤ 0 := by
  rw [equation49_phase_sqrt_eq_rootPhase L t ht]
  have hmono := strictMonoOn_scalarLogTailPhase (d := 1) (L := L)
    (beta := (1 : ℝ) / 2) (by norm_num : 0 < (1 : ℝ)) (by
      unfold scalarPhaseExponent
      norm_num)
  exact (hmono.monotoneOn ht hT htT).trans_eq rootT

/-- Above a critical cutoff root, the phase used in the equation-(49)
soft cutoff is nonnegative. -/
theorem equation49_phase_nonneg_above_critical_root
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hTt : T ≤ t)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    0 ≤ VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
      (Real.sqrt t) := by
  rw [equation49_phase_sqrt_eq_rootPhase L t ht]
  have hmono := strictMonoOn_scalarLogTailPhase (d := 1) (L := L)
    (beta := (1 : ℝ) / 2) (by norm_num : 0 < (1 : ℝ)) (by
      unfold scalarPhaseExponent
      norm_num)
  exact rootT ▸ hmono.monotoneOn hT ht hTt

/-- Uniform negative-side cutoff deficit: the exact scalar form required on
`[0,T]` after the critical root split. -/
theorem critical_softCutoff_deficit_le
    {s : ℝ} (_hs : s ≤ 0) :
    0 ≤ 1 - scalarEquation49SoftCutoff s ∧
      1 - scalarEquation49SoftCutoff s ≤ Real.exp s / 2 := by
  rw [scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one]
  simpa using spectralSoftCutoff_loss_sandwich (s := s) (a := (1 : ℝ)) (by norm_num)

/-- Uniform positive-side cutoff tail: the exact scalar form required on
`[T,∞)` after the critical root split. -/
theorem critical_softCutoff_le_exp_neg_half {s : ℝ} (_hs : 0 ≤ s) :
    scalarEquation49SoftCutoff s ≤ Real.exp (-s / 2) := by
  rw [scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one]
  have h := spectralSoftCutoff_sq_mul_exp_mul_le_one (s := s) (a := (1 : ℝ))
    (by norm_num)
  have h' : (spectralSoftCutoff s 1) ^ 2 * Real.exp s ≤ 1 := by
    simpa using h
  have hmain : (spectralSoftCutoff s 1) ^ 2 ≤ Real.exp (-s) := by
    have he : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add]
      norm_num
    calc
      (spectralSoftCutoff s 1) ^ 2 =
          ((spectralSoftCutoff s 1) ^ 2 * Real.exp s) * Real.exp (-s) := by
            calc
              (spectralSoftCutoff s 1) ^ 2 =
                  (spectralSoftCutoff s 1) ^ 2 * 1 := (mul_one _).symm
              _ = (spectralSoftCutoff s 1) ^ 2 *
                  (Real.exp s * Real.exp (-s)) := by rw [he]
              _ = _ := by ring
      _ ≤ 1 * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _ = Real.exp (-s) := one_mul _
  have hleft : 0 ≤ spectralSoftCutoff s 1 := spectralSoftCutoff_nonneg (by norm_num)
  have hright : 0 ≤ Real.exp (-s / 2) := (Real.exp_pos _).le
  have hsquare : (Real.exp (-s / 2)) ^ 2 = Real.exp (-s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hsquare] at hmain
  nlinarith

/-- Root-indexed positive-side decay, ready for the improper tail integral. -/
theorem critical_root_above_tail_bound
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hTt : T ≤ t)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
          (Real.sqrt t)) ≤
      Real.exp (-(VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) / 2) :=
  critical_softCutoff_le_exp_neg_half
    (equation49_phase_nonneg_above_critical_root hT ht hTt rootT)

/-- Root-indexed form of the negative-side bound, ready for multiplication by
the positive critical weight in the finite-interval integral. -/
theorem critical_root_below_deficit_bound
    {L T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T)
    (rootT : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 L
      ((1 : ℝ) / 2) T = 0) :
    0 ≤ 1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
          (Real.sqrt t)) ∧
      1 - scalarEquation49SoftCutoff
        (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L ((1 : ℝ) / 2)
          (Real.sqrt t)) ≤
        Real.exp (VPSP.R7LogTailScalarPhaseFactorization.scalarLogTailPhase L
          ((1 : ℝ) / 2) (Real.sqrt t)) / 2 :=
  critical_softCutoff_deficit_le
    (equation49_phase_nonpos_below_critical_root hT ht htT rootT)

end
end VPSP.R7LogTailCriticalSoftCutoffAtom

#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.scalarEquation49SoftCutoff_eq_spectralSoftCutoff_one
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.equation49_phase_nonpos_below_critical_root
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.equation49_phase_nonneg_above_critical_root
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.critical_softCutoff_deficit_le
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.critical_softCutoff_le_exp_neg_half
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.critical_root_above_tail_bound
#print axioms VPSP.R7LogTailCriticalSoftCutoffAtom.critical_root_below_deficit_bound
