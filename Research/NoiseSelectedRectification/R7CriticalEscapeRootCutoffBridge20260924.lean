import Research.NoiseSelectedRectification.R7CriticalEscapeHGCutoffSubstitution20260924
import Research.NoiseSelectedRectification.R7CriticalManuscriptCutoffAlignment20260924

/-!
# R7 critical root to escape `g` cutoff bridge

The scalar phase root uses the raw cutoff `T`, whereas the internal escape
coordinate uses `A = log (1 + T)`. This module proves their exact algebraic
interface only. It constructs neither a root nor a root sequence and makes
no density, reference, integration, or limiting assertion.
-/

namespace VPSP.R7CriticalEscapeRootCutoffBridge20260924

open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7LogTailScalarPhaseRootAtoms
noncomputable section

/-- A nonnegative critical scalar root, transported to the logarithmic escape
coordinate, satisfies precisely the supplied cutoff premise required by the
internal h/g density middleware. -/
theorem criticalEscapeG_log_one_add_eq_two_mul_L_of_scalar_root
    (L T : ℝ) (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    criticalEscapeG (Real.log (1 + T)) = 2 * L := by
  have hcut : T - Real.log (1 + T) = 2 * L :=
    (scalarLogTailPhase_critical_root_iff_manuscriptCutoff L T).mp hroot
  have hpos : 0 < 1 + T := by linarith
  unfold criticalEscapeG
  rw [Real.exp_log hpos]
  linarith

/-- The same bridge stated for a separately named escape scale. The equality
`A = log (1+T)` is essential: the raw cutoff `T` itself is not the argument of
`criticalEscapeG` in the h/g density formula. -/
theorem criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale
    (L T A : ℝ) (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0)
    (hA : A = Real.log (1 + T)) :
    criticalEscapeG A = 2 * L := by
  rw [hA]
  exact criticalEscapeG_log_one_add_eq_two_mul_L_of_scalar_root L T hT hroot

end
end VPSP.R7CriticalEscapeRootCutoffBridge20260924

#print axioms VPSP.R7CriticalEscapeRootCutoffBridge20260924.criticalEscapeG_log_one_add_eq_two_mul_L_of_scalar_root
#print axioms VPSP.R7CriticalEscapeRootCutoffBridge20260924.criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale
