import Research.NoiseSelectedRectification.R7EscapeL1BaseTransport20260924
import Research.NoiseSelectedRectification.R7SelectedRootCriticalPositivity20260923

/-!
# Critical manuscript cutoff alignment

At the critical scalar parameters, the existing Lean root equation is exactly
the cutoff equation printed in the R7 manuscript.  This is an algebraic
alignment atom; it supplies neither root existence nor the uniform escape-law
asymptotic.
-/
namespace VPSP.R7CriticalManuscriptCutoffAlignment20260924

open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7SelectedRootCriticalPositivity20260923
noncomputable section

/-- The manuscript critical cutoff equation. -/
def criticalManuscriptCutoffEquation (L T : ℝ) : Prop :=
  T - Real.log (1 + T) = 2 * L

/-- The manuscript logarithmic escape scale attached to a cutoff. -/
def criticalManuscriptEscapeScale (T : ℝ) : ℝ := Real.log (1 + T)

/-- The project critical phase root is exactly the manuscript cutoff equation. -/
theorem scalarLogTailPhase_critical_root_iff_manuscriptCutoff
    (L T : ℝ) :
    scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0 ↔
      criticalManuscriptCutoffEquation L T := by
  unfold criticalManuscriptCutoffEquation scalarLogTailPhase
  norm_num
  ring_nf
  constructor <;> intro h <;> linarith

/-- Once a critical root is selected, its escape scale is literally the
manuscript denominator `log(1+T)`. -/
theorem critical_root_escapeScale_eq_manuscript
    (L T : ℝ) (_hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    criticalManuscriptEscapeScale T = Real.log (1 + T) := rfl

/-- A nonnegative selected critical root at a positive natural cutoff has a
strictly positive manuscript escape scale.  This supplies the positivity
needed before the scale may be used in the physical escape-density interface. -/
theorem criticalManuscriptEscapeScale_pos_of_nat_pos
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    {n : ℕ} (hn : 0 < n) :
    0 < criticalManuscriptEscapeScale (T n) := by
  have hTpos : 0 < T n :=
    critical_root_pos_of_nat_pos T hT_nonneg hroot hn
  unfold criticalManuscriptEscapeScale
  apply Real.log_pos
  linarith

/-- The shifted critical cutoff sequence always has positive manuscript escape
scale, without a separate side condition on its index. -/
theorem criticalManuscriptEscapeScale_pos_succ
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    0 < criticalManuscriptEscapeScale (T (n + 1)) := by
  apply criticalManuscriptEscapeScale_pos_of_nat_pos T hT_nonneg hroot
  omega

end
end VPSP.R7CriticalManuscriptCutoffAlignment20260924

#print axioms VPSP.R7CriticalManuscriptCutoffAlignment20260924.scalarLogTailPhase_critical_root_iff_manuscriptCutoff
#print axioms VPSP.R7CriticalManuscriptCutoffAlignment20260924.critical_root_escapeScale_eq_manuscript
#print axioms VPSP.R7CriticalManuscriptCutoffAlignment20260924.criticalManuscriptEscapeScale_pos_of_nat_pos
#print axioms VPSP.R7CriticalManuscriptCutoffAlignment20260924.criticalManuscriptEscapeScale_pos_succ
