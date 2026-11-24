import Research.NoiseSelectedRectification.R7UniformEscapeTargetMiddleware20260924
import Research.NoiseSelectedRectification.R7CriticalEscapeScaleNormalizerRatio20260924
import Research.NoiseSelectedRectification.R7CriticalEscapePhaseDivergence20260924

/-!
# R7 critical source-density pointwise limit

This module combines three literal successor-indexed atoms: the manuscript
scale/normalizer ratio, the Jacobian correction, and the phase soft cutoff.
The resulting statements concern exactly the `criticalSourceQL` appearing in
the finite-parameter full-posterior density identity.
-/

namespace VPSP.R7CriticalSourceQLPointwiseLimit20260924

open Filter Topology
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7CriticalManuscriptEscapeScaleGrowth20260924
open VPSP.R7CriticalEscapeScaleNormalizerRatio20260924
open VPSP.R7CriticalEscapePhaseDivergence20260924
open VPSP.R7UniformEscapeTargetMiddleware20260924
open VPSP.R7FullEscapeQLInterface20260924
open VPSP.R7CriticalRootSelection20260924

noncomputable section

/-- At every fixed point strictly inside the unit escape interval, the exact
successor-indexed scalar critical density tends to one. -/
theorem tendsto_criticalSourceQL_succ_one
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ =>
      criticalSourceQL (((n + 1 : ℕ) : ℝ))
        (criticalManuscriptEscapeScale (T (n + 1))) r)
      atTop (𝓝 1) := by
  let A : ℕ → ℝ := fun n => criticalManuscriptEscapeScale (T (n + 1))
  have hA : Tendsto A atTop atTop :=
    tendsto_criticalManuscriptEscapeScale_succ_atTop T hT hroot
  have hratio :=
    tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one
      T hT hroot
  have hh := tendsto_criticalEscapeH_mul_atTop_one A hA hr0
  have hd := tendsto_criticalEscapeDsoft_phase_one A hA hr0 hr1
  have hprod := hratio.mul (hh.mul hd)
  simpa [A, criticalSourceQL, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using hprod

/-- At every fixed point above the unit escape interval, the exact
successor-indexed scalar critical density tends to zero. -/
theorem tendsto_criticalSourceQL_succ_zero
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    {r : ℝ} (hr1 : 1 < r) :
    Tendsto (fun n : ℕ =>
      criticalSourceQL (((n + 1 : ℕ) : ℝ))
        (criticalManuscriptEscapeScale (T (n + 1))) r)
      atTop (𝓝 0) := by
  let A : ℕ → ℝ := fun n => criticalManuscriptEscapeScale (T (n + 1))
  have hA : Tendsto A atTop atTop :=
    tendsto_criticalManuscriptEscapeScale_succ_atTop T hT hroot
  have hratio :=
    tendsto_criticalManuscriptEscapeScale_succ_div_scalarEquation49K_one
      T hT hroot
  have hh := tendsto_criticalEscapeH_mul_atTop_one A hA (lt_trans zero_lt_one hr1)
  have hd := tendsto_criticalEscapeDsoft_phase_zero A hA hr1
  have hprod := hratio.mul (hh.mul hd)
  simpa [A, criticalSourceQL, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using hprod

/-- Canonical selected-root specialization below the unit interface. -/
theorem tendsto_selectedCriticalRoots_criticalSourceQL_one
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ =>
      criticalSourceQL (((n + 1 : ℕ) : ℝ))
        (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r)
      atTop (𝓝 1) :=
  tendsto_criticalSourceQL_succ_one criticalRootSequence
    criticalRootSequence_nonneg criticalRootSequence_spec hr0 hr1

/-- Canonical selected-root specialization above the unit interface. -/
theorem tendsto_selectedCriticalRoots_criticalSourceQL_zero
    {r : ℝ} (hr1 : 1 < r) :
    Tendsto (fun n : ℕ =>
      criticalSourceQL (((n + 1 : ℕ) : ℝ))
        (criticalManuscriptEscapeScale (criticalRootSequence (n + 1))) r)
      atTop (𝓝 0) :=
  tendsto_criticalSourceQL_succ_zero criticalRootSequence
    criticalRootSequence_nonneg criticalRootSequence_spec hr1

end
end VPSP.R7CriticalSourceQLPointwiseLimit20260924

#print axioms VPSP.R7CriticalSourceQLPointwiseLimit20260924.tendsto_criticalSourceQL_succ_one
#print axioms VPSP.R7CriticalSourceQLPointwiseLimit20260924.tendsto_criticalSourceQL_succ_zero
#print axioms VPSP.R7CriticalSourceQLPointwiseLimit20260924.tendsto_selectedCriticalRoots_criticalSourceQL_one
#print axioms VPSP.R7CriticalSourceQLPointwiseLimit20260924.tendsto_selectedCriticalRoots_criticalSourceQL_zero
