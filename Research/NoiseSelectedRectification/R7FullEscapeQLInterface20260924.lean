import Research.NoiseSelectedRectification.R7CriticalEscapeRootHGDensityComposition20260924
import Research.NoiseSelectedRectification.R7FullPosteriorEscapeReferenceDensity20260924

/-!
# R7 full escape density / equation-(17) scalar interface

This atom transcribes the scalar density displayed in equation (17) of the
active log-tail source into the current Lean symbols.  The actual escape law
uses counting measure on `Bool` times Lebesgue measure, whereas the source
uses a fair sign and one scalar density.  Consequently its exact conclusion
is the per-sign factor `q_L / 2`.

The root/cutoff relation is an explicit hypothesis.  This file neither
constructs a root nor asserts a limiting statement.
-/

namespace VPSP.R7FullEscapeQLInterface20260924

open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7CriticalEscapeHGCutoffSubstitution20260924
open VPSP.R7CriticalEquation17LikeDensity20260924
open VPSP.R7CriticalEscapeRootCutoffBridge20260924
open VPSP.R7CriticalEscapeRootHGDensityComposition20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- The scalar `r` density displayed as `q_L` in equation (17), transcribed
into the current `h`, `g`, soft-cutoff, and equation-(49) normalizer symbols.
It is a scalar Lebesgue density; the sign law is deliberately not folded into
this definition. -/
noncomputable def criticalSourceQL (L A r : ℝ) : ℝ :=
  A * criticalEscapeH (A * r) *
    criticalEscapeDsoft (criticalEscapeG (A * r) - criticalEscapeG A) /
      scalarEquation49K L ((1 : ℝ) / 2)

/-- With the source's critical cutoff relation, the actual full posterior
escape density on either Boolean branch is exactly half the transcribed scalar
equation-(17) density.  The factor one half is forced by the two equal
counting-measure branches of `escapePositiveReference`. -/
theorem fullEscapeReferenceDensity_critical_eq_half_sourceQL
    (L A : ℝ) (s : EscapeSign) (r : ℝ)
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2))
    (hcutoff : criticalEscapeG A = 2 * L) :
    fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r) =
      ENNReal.ofReal (criticalSourceQL L A r / 2) := by
  calc
    fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r) =
        criticalEquation17LikeDensity L A (s, r) :=
      fullEscapeReferenceDensity_critical_eq_equation17LikeDensity L A s r hA hr
    _ = criticalEscapeHGDensity L A (s, r) :=
      criticalEquation17LikeDensity_eq_criticalEscapeHGDensity L A s r hr
    _ = ENNReal.ofReal
        (A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) *
          criticalEscapeH (A * r) *
            criticalEscapeDsoft (criticalEscapeG (A * r) - criticalEscapeG A)) :=
      criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff L A s r hA hr hK hcutoff
    _ = ENNReal.ofReal (criticalSourceQL L A r / 2) := by
      congr 1
      unfold criticalSourceQL
      field_simp [hK.ne']

/-- A raw scalar critical root supplies the cutoff hypothesis required by the
equation-(17) interface once its logarithmic scale has been named. -/
theorem fullEscapeReferenceDensity_critical_eq_half_sourceQL_of_scalar_root
    (L T A : ℝ) (s : EscapeSign) (r : ℝ)
    (hT : 0 ≤ T)
    (hroot : VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
      1 L ((1 : ℝ) / 2) T = 0)
    (hscale : A = Real.log (1 + T))
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r) =
      ENNReal.ofReal (criticalSourceQL L A r / 2) := by
  apply fullEscapeReferenceDensity_critical_eq_half_sourceQL L A s r hA hr hK
  exact criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale L T A hT hroot hscale

end
end VPSP.R7FullEscapeQLInterface20260924

#print axioms VPSP.R7FullEscapeQLInterface20260924.fullEscapeReferenceDensity_critical_eq_half_sourceQL
#print axioms VPSP.R7FullEscapeQLInterface20260924.fullEscapeReferenceDensity_critical_eq_half_sourceQL_of_scalar_root
