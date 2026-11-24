import Research.NoiseSelectedRectification.R7CriticalEscapeRootCutoffBridge20260924

/-!
# R7 critical scalar-root composition with internal h/g density

This composes the raw critical-root-to-logarithmic-cutoff bridge with the
already checked h/g density cutoff substitution.  It remains a pointwise
identity for the internal per-sign `ENNReal` density.  In particular, it does
not select or construct a root and does not identify a manuscript density.
-/

namespace VPSP.R7CriticalEscapeRootHGDensityComposition20260924

open scoped ENNReal
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7CriticalEscapeHGCutoffSubstitution20260924
open VPSP.R7CriticalEscapeRootCutoffBridge20260924
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
noncomputable section

/-- At a separately named positive logarithmic escape scale arising from a
supplied nonnegative raw critical root, the internal positive per-sign density
has the h/g/Dsoft formula with `g A` in its cutoff argument. -/
theorem criticalEscapeHGDensity_eq_of_scalar_root_escapeScale
    (L T A : ℝ) (s : EscapeSign) (r : ℝ)
    (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0)
    (hscale : A = Real.log (1 + T))
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    criticalEscapeHGDensity L A (s, r) =
      ENNReal.ofReal
        (A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) *
          criticalEscapeH (A * r) *
            criticalEscapeDsoft (criticalEscapeG (A * r) - criticalEscapeG A)) := by
  apply criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff L A s r hA hr hK
  exact criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale L T A hT hroot hscale

end
end VPSP.R7CriticalEscapeRootHGDensityComposition20260924

#print axioms VPSP.R7CriticalEscapeRootHGDensityComposition20260924.criticalEscapeHGDensity_eq_of_scalar_root_escapeScale
