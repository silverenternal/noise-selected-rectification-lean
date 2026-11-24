import Mathlib

/-!
# Scalar polynomial log-tail phase: calculus and cutoff-root atoms

This file formalizes only the one-variable calculus used in equations
(40)--(42) of `log_tail_fixed_codimension_polynomial_phase_extension.tex`.
For positive real `d`, the phase is
`S_L(t) = t/d - 2L - 2β log(1+t)` on the physical half-line `t ≥ 0`.

The results are deliberately conditional: strict increase and hence cutoff
root uniqueness require `d * β ≤ 1/2`; existence is supplied only from a
separate sign bracket.  No cutoff asymptotics, integration estimate, or
posterior/TV conclusion is asserted here.
-/

namespace VPSP.R7LogTailScalarPhaseRootAtoms

open Set

noncomputable section

/-- The scalar phase in the fixed-codimension polynomial log-tail family. -/
def scalarLogTailPhase (d L beta t : ℝ) : ℝ :=
  t / d - 2 * L - 2 * beta * Real.log (1 + t)

/-- The phase exponent `q=dβ` used in the manuscript. -/
def scalarPhaseExponent (d beta : ℝ) : ℝ := d * beta

/-- Exact derivative of the scalar phase at every physical interior point. -/
theorem hasDerivAt_scalarLogTailPhase
    {d L beta t : ℝ} (hd : d ≠ 0) (ht : 0 < t) :
    HasDerivAt (scalarLogTailPhase d L beta)
      (1 / d - 2 * beta / (1 + t)) t := by
  unfold scalarLogTailPhase
  have h_one_add : 1 + t ≠ 0 := ne_of_gt (by linarith)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x))
      (1 / (1 + t)) t := by
    convert (Real.hasDerivAt_log h_one_add).comp t
      ((hasDerivAt_const t 1).add (hasDerivAt_id t)) using 1
    · rfl
    · rfl
    · ext x
      rfl
    · field_simp
      ring
  convert (((hasDerivAt_id t).div_const d).sub
      (hasDerivAt_const t (2 * L))).sub
      ((hasDerivAt_const t (2 * beta)).mul hlog) using 1
  · rfl
  · rfl
  · ext x
    change x / d - 2 * L - 2 * beta * Real.log (1 + x) =
      (x / d - 2 * L) - (2 * beta) * Real.log (1 + x)
    ring
  · field_simp
    ring

/-- Equation (40) in literal derivative form. -/
theorem deriv_scalarLogTailPhase
    {d L beta t : ℝ} (hd : d ≠ 0) (ht : 0 < t) :
    deriv (scalarLogTailPhase d L beta) t =
      1 / d - 2 * beta / (1 + t) :=
  (hasDerivAt_scalarLogTailPhase hd ht).deriv

/-- Under `q=dβ≤1/2`, the derivative is strictly positive for `t>0`.
This permits endpoint equality only at `t=0`. -/
theorem scalarLogTailPhase_deriv_pos
    {d L beta t : ℝ} (hd : 0 < d)
    (hq : scalarPhaseExponent d beta ≤ 1 / 2) (ht : 0 < t) :
    0 < deriv (scalarLogTailPhase d L beta) t := by
  rw [deriv_scalarLogTailPhase hd.ne' ht]
  unfold scalarPhaseExponent at hq
  have hdt : 0 < d * (1 + t) := mul_pos hd (by linarith)
  have hnum : 0 < (1 + t) - 2 * (d * beta) := by
    nlinarith
  rw [show 1 / d - 2 * beta / (1 + t) =
      ((1 + t) - 2 * (d * beta)) / (d * (1 + t)) by field_simp]
  exact div_pos hnum hdt

/-- The phase is continuous on the physical half-line. -/
theorem continuousOn_scalarLogTailPhase (d L beta : ℝ) :
    ContinuousOn (scalarLogTailPhase d L beta) (Ici 0) := by
  unfold scalarLogTailPhase
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · exact continuousOn_id.div_const d
    · exact continuousOn_const
  · apply ContinuousOn.mul
    · exact continuousOn_const
    · apply ContinuousOn.log
      · exact continuousOn_const.add continuousOn_id
      · intro x hx
        change 0 ≤ x at hx
        linarith

/-- Under the subcritical/critical condition, the physical phase is strictly
increasing. -/
theorem strictMonoOn_scalarLogTailPhase
    {d L beta : ℝ} (hd : 0 < d)
    (hq : scalarPhaseExponent d beta ≤ 1 / 2) :
    StrictMonoOn (scalarLogTailPhase d L beta) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (continuousOn_scalarLogTailPhase d L beta)
  intro t ht
  rw [interior_Ici] at ht
  exact scalarLogTailPhase_deriv_pos hd hq ht

/-- A sign bracket produces a physical cutoff root. -/
theorem exists_scalarLogTailPhase_root_of_bracket
    {d L beta a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hleft : scalarLogTailPhase d L beta a ≤ 0)
    (hright : 0 ≤ scalarLogTailPhase d L beta b) :
    ∃ T ∈ Icc a b, scalarLogTailPhase d L beta T = 0 := by
  have hcont : ContinuousOn (scalarLogTailPhase d L beta) (Icc a b) :=
    (continuousOn_scalarLogTailPhase d L beta).mono (by
      intro x hx
      exact le_trans ha hx.1)
  have himage := intermediate_value_Icc hab hcont
  have hzero : (0 : ℝ) ∈ Icc (scalarLogTailPhase d L beta a)
      (scalarLogTailPhase d L beta b) := ⟨hleft, hright⟩
  rcases himage hzero with ⟨T, hT, hvalue⟩
  exact ⟨T, hT, hvalue⟩

/-- Under the phase condition, a physical cutoff root is unique. -/
theorem scalarLogTailPhase_root_unique
    {d L beta T U : ℝ} (hd : 0 < d)
    (hq : scalarPhaseExponent d beta ≤ 1 / 2)
    (hT : 0 ≤ T) (hU : 0 ≤ U)
    (rootT : scalarLogTailPhase d L beta T = 0)
    (rootU : scalarLogTailPhase d L beta U = 0) : T = U := by
  exact (strictMonoOn_scalarLogTailPhase (L := L) hd hq).injOn hT hU
    (rootT.trans rootU.symm)

/-- Exact cutoff equation after multiplying `S_L(T)=0` by `d`. -/
theorem scalarLogTailPhase_root_iff
    {d L beta T : ℝ} (hd : d ≠ 0) :
    scalarLogTailPhase d L beta T = 0 ↔
      T = 2 * d * L + 2 * d * beta * Real.log (1 + T) := by
  unfold scalarLogTailPhase
  field_simp
  constructor <;> intro h <;> nlinarith

/-- The critical remainder used after the logarithmic cutoff coordinate. -/
def criticalRemainder (t : ℝ) : ℝ := t - Real.log (1 + t)

/-- Exact derivative of the critical remainder away from the logarithmic
singularity. -/
theorem deriv_criticalRemainder {t : ℝ} (ht : -1 < t) :
    deriv criticalRemainder t = 1 - 1 / (1 + t) := by
  unfold criticalRemainder
  have hne : 1 + t ≠ 0 := ne_of_gt (by linarith)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x))
      (1 / (1 + t)) t := by
    convert (Real.hasDerivAt_log hne).comp t
      ((hasDerivAt_const t 1).add (hasDerivAt_id t)) using 1
    · rfl
    · rfl
    · ext x
      rfl
    · field_simp
      ring
  have hfun : (fun x : ℝ => x - Real.log (1 + x)) =
      id - (fun x : ℝ => Real.log (1 + x)) := by
    ext x
    rfl
  rw [hfun]
  exact ((hasDerivAt_id t).sub hlog).deriv

/-- On the tail used in the critical soft-cutoff argument, the critical
remainder has derivative at least `1/2`. -/
theorem half_le_deriv_criticalRemainder {t : ℝ} (ht : 1 ≤ t) :
    1 / 2 ≤ deriv criticalRemainder t := by
  rw [deriv_criticalRemainder (by linarith)]
  have hpos : 0 < 1 + t := by linarith
  rw [show 1 - 1 / (1 + t) = t / (1 + t) by field_simp; ring]
  apply (le_div_iff₀ hpos).2
  nlinarith

/-- At the critical exponent `q=1/2`, subtracting the cutoff-root equation
rewrites the entire phase as the exact critical-remainder difference used in
the manuscript after equation (42). -/
theorem scalarLogTailPhase_eq_criticalRemainder_sub
    {d L beta T t : ℝ} (hd : d ≠ 0)
    (hq : scalarPhaseExponent d beta = 1 / 2)
    (rootT : scalarLogTailPhase d L beta T = 0) :
    scalarLogTailPhase d L beta t =
      (criticalRemainder t - criticalRemainder T) / d := by
  have hroot := (scalarLogTailPhase_root_iff hd).mp rootT
  unfold scalarPhaseExponent at hq
  have hcoef : 2 * d * beta = 1 := by nlinarith [hq]
  have hcoef' : d * 2 * beta = 1 := by nlinarith [hq]
  rw [hcoef] at hroot
  unfold scalarLogTailPhase criticalRemainder
  field_simp
  rw [hcoef']
  linarith

/-- Equivalent `q=dβ` form of the exact cutoff equation. -/
theorem scalarLogTailPhase_root_iff_exponent
    {d L beta T : ℝ} (hd : d ≠ 0) :
    scalarLogTailPhase d L beta T = 0 ↔
      T = 2 * d * L + 2 * scalarPhaseExponent d beta * Real.log (1 + T) := by
  rw [scalarLogTailPhase_root_iff hd]
  unfold scalarPhaseExponent
  ring_nf

end

end VPSP.R7LogTailScalarPhaseRootAtoms

#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.hasDerivAt_scalarLogTailPhase
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase_deriv_pos
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.strictMonoOn_scalarLogTailPhase
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.exists_scalarLogTailPhase_root_of_bracket
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase_root_unique
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.half_le_deriv_criticalRemainder
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase_eq_criticalRemainder_sub
#print axioms VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase_root_iff
