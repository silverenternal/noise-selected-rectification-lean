import Research.NoiseSelectedRectification.R7CriticalEscapeHGEnnrealLift20260924

/-!
# R7 critical escape h/g cutoff substitution

This file makes one supplied critical-cutoff equation available in the
already proved pointwise internal per-sign `ENNReal` density formula.  It does
not construct a cutoff/root or identify a manuscript density.
-/

namespace VPSP.R7CriticalEscapeHGCutoffSubstitution20260924

open scoped ENNReal
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7CriticalEscapeHGEnnrealLift20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- A supplied critical-cutoff relation rewrites only the internal `Dsoft`
argument in the positive, per-sign escape-density formula. -/
lemma criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff
    (L A : ℝ) (s : EscapeSign) (r : ℝ)
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2))
    (hcutoff : criticalEscapeG A = 2 * L) :
    criticalEscapeHGDensity L A (s, r) =
      ENNReal.ofReal
        (A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) *
          criticalEscapeH (A * r) *
            criticalEscapeDsoft (criticalEscapeG (A * r) - criticalEscapeG A)) := by
  rw [criticalEscapeHGDensity_eq_ofReal_h_dsoft L A s r hA hr hK]
  rw [hcutoff]

end
end VPSP.R7CriticalEscapeHGCutoffSubstitution20260924

#print axioms VPSP.R7CriticalEscapeHGCutoffSubstitution20260924.criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff
