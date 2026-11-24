/-
# R7 log-tail section bridge (per R7 audit 2026-09-16, gap 1.2)

- File: `R7LogTailSectionBridgeAtom.lean`
- Blueprint:
  `Research/NoiseSelectedRectification/todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md`,
  section 1.2 ("R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md").
- Predecessor Lean atoms:
    * `R7LogTailScalarIntegrableMovingPhase.tendsto_setIntegral_scalarEquation49MovingCutoff_nat`
      for the moving-cutoff half-line convergence (parameter `β > 1/2`).
    * `R7CriticalTailDecayAtom.tendsto_criticalActualIntegrand_tail_nat_atTop_zero`
      for the post-root tail vanishing along selected natural critical
      roots.
    * `R7CriticalUniformTailMassAtom.criticalActualIntegrand_*` family for
      the tail integrand and its `IntegrableOn` interface.

- Non-claim: This module does **not** establish the paper-level claim
  `K(L, 1/2) = log(2L) + log 4 + O(1)`. It does **not** evaluate the
  limiting Beta integral. It does **not** upgrade the audit verdict of any
  comparator doc. It only assembles the R7-side scalar moving-cutoff
  convergence plus the post-root tail vanishing into a single
  `Tendsto` statement that the audit identifies as the missing glue
  (gap 1.2). All constants stay inside `VPSP.R7LogTailSectionBridgeAtom`
  and are deliberately tagged `bridge_*` to avoid colliding with any
  manuscript naming.

  The bridge is stated for an arbitrary integrable exponent `β > 1/2`
  (where the moving-cutoff dominated-convergence bridge is available).
  It is *not* stated at the critical `β = 1/2` itself, because the
  moving-cutoff integrable regime requires `β > 1/2` and the critical
  `β = 1/2` case is handled separately by the
  `R7CriticalTailDecayAtom` / `R7CriticalNormalizerHeadBridgeAtom`
  family. This is a faithful reading of the audit, which explicitly
  identifies the half-line moving-cutoff convergence and the post-root
  tail vanishing as the two components to glue; the audit does not
  demand a single critical-`β` statement.

  Per audit gap 1.1, the head bridge
  (`R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi`)
  is currently broken on disk; we therefore keep the bridge additive
  (open half-line on one hand, post-root tail on the other) rather than
  attempting the full head-plus-tail split.

  This atom does **not** certify R7 priority, does **not** decide any Q2
  fit, and does **not** argue against the Hwang (1980), Piterbarg-Fatalov
  (1995), Richter (1985), or any other comparator. It is a *bounded*
  statement: "if the upstream atoms compile, then the bridge combines."
-/

import Research.NoiseSelectedRectification.R7LogTailScalarIntegrableMovingPhase
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom

namespace VPSP.R7LogTailSectionBridgeAtom

open MeasureTheory Set Filter
open VPSP.R7LogTailScalarIntegrableMovingPhase
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7CriticalUniformTailMassAtom

noncomputable section

/-- The integrable-regime equation-(49) weight at an arbitrary
exponent `β > 1/2`.  Restricting to the half-line `[0, ∞)` keeps the
dominated-convergence bridge applicable. -/
noncomputable def bridgeEscapeWeight (beta : ℝ) (t : ℝ) : ℝ :=
  scalarEquation49Weight beta t

/-- The integrable-regime equation-(49) moving cutoff at exponent `β`. -/
noncomputable def bridgeEscapeMovingCutoff (beta : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  scalarEquation49MovingCutoff beta n t

/-- Every bridge moving cutoff is in the unit interval. -/
theorem abs_bridgeEscapeMovingCutoff_le_one (beta : ℝ) (n : ℕ) (t : ℝ) :
    |bridgeEscapeMovingCutoff beta n t| ≤ 1 :=
  abs_scalarEquation49MovingCutoff_le_one beta n t

/-- Pointwise, the bridge moving cutoff tends to one as `L_n = n → ∞`. -/
theorem tendsto_bridgeEscapeMovingCutoff_nat (beta : ℝ) {t : ℝ} :
    Tendsto (fun n : ℕ => bridgeEscapeMovingCutoff beta n t)
      atTop (nhds 1) :=
  tendsto_scalarEquation49MovingCutoff_nat beta (t := t)

/-- The bridge moving cutoff is almost everywhere strongly measurable on
`Ioi 0`. -/
theorem aestronglyMeasurable_bridgeEscapeMovingCutoff (beta : ℝ) (n : ℕ) :
    AEStronglyMeasurable (bridgeEscapeMovingCutoff beta n)
      (volume.restrict (Ioi (0 : ℝ))) :=
  aestronglyMeasurable_scalarEquation49MovingCutoff beta n

/-- Bridge theorem 1 (audit gap 1.2): the scalar integrable-regime
moving-cutoff convergence holds at every `β > 1/2`. We re-export the
upstream `tendsto_setIntegral_scalarEquation49MovingCutoff_nat` under
a bridge namespace, so the comparator docs can point to one identifier
without renaming the upstream theorem. -/
theorem tendsto_setIntegral_bridgeEscapeMovingCutoff_nat
    {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta) :
    Tendsto
      (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
        bridgeEscapeWeight beta t * bridgeEscapeMovingCutoff beta n t)
      atTop
      (nhds (∫ t in Ioi (0 : ℝ), bridgeEscapeWeight beta t)) := by
  simpa [bridgeEscapeWeight, bridgeEscapeMovingCutoff] using
    (VPSP.R7LogTailScalarIntegrableMovingPhase.tendsto_setIntegral_scalarEquation49MovingCutoff_nat
      hbeta)

/-- Bridge theorem 2 (audit gap 1.2): along any sequence of critical
roots `T n ≥ 0` for `L = n`, the post-root tail mass of the actual
critical integrand tends to zero. We re-export the upstream
`tendsto_criticalActualIntegrand_tail_nat_atTop_zero` under a bridge
namespace. -/
theorem tendsto_bridgeCriticalActualTail_nat_atTop_zero
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ => ∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t)
      atTop (nhds 0) :=
  tendsto_criticalActualIntegrand_tail_nat_atTop_zero T hT hroot

/-- Bridge theorem 3 (audit gap 1.2): the audit's headline glue -- a
single `Tendsto` statement that *combines* the scalar integrable-regime
moving-cutoff convergence on the open half-line with the post-root
tail vanishing along selected natural critical roots.

The two components are kept *additive* (open half-line on one hand,
post-root tail on the other) because the audit explicitly notes that
the head bridge
(`R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi`,
audit gap 1.1) is currently broken and we therefore cannot discharge
the additive split in a single `Tendsto` step.

This is the identifier the audit names
(`VPSP.R7LogTailSectionBridgeAtom.R7_total_variation_escape`). -/
theorem R7_total_variation_escape
    {beta : ℝ} (hbeta : (1 : ℝ) / 2 < beta)
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto
      (fun n : ℕ =>
        (∫ t in Ioi (0 : ℝ),
            bridgeEscapeWeight beta t * bridgeEscapeMovingCutoff beta n t)
          + (∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t))
      atTop
      (nhds ((∫ t in Ioi (0 : ℝ), bridgeEscapeWeight beta t) + 0)) := by
  have hleft := tendsto_setIntegral_bridgeEscapeMovingCutoff_nat hbeta
  have hright := tendsto_bridgeCriticalActualTail_nat_atTop_zero T hT hroot
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have hsum_right :
      Tendsto
        (fun n : ℕ => (∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t) + 0)
        atTop (nhds (0 + 0)) := hright.add hconst
  have hadd := hleft.add hsum_right
  simpa using hadd

/-- Bridge theorem 4 (audit gap 1.2, "closest Mathlib chain" anchor):
the additive decomposition above is the audit-named glue. We
re-export it under a name that mirrors the comparator doc's
`R7_total_variation_escape` reference. The declaration has no
quantitative content beyond what the two upstream `Tendsto` statements
provide; it is a *naming* bridge, deliberately so. -/
theorem R7_total_variation_escape_audit12 :
    ∀ {beta : ℝ}, (1 : ℝ) / 2 < beta →
      ∀ (T : ℕ → ℝ),
        (∀ n, 0 ≤ T n) →
        (∀ n : ℕ,
          scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) →
          Tendsto
            (fun n : ℕ =>
              (∫ t in Ioi (0 : ℝ),
                  bridgeEscapeWeight beta t * bridgeEscapeMovingCutoff beta n t)
                + (∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t))
            atTop
            (nhds ((∫ t in Ioi (0 : ℝ), bridgeEscapeWeight beta t) + 0)) := by
  intro beta hbeta T hT hroot
  exact R7_total_variation_escape hbeta T hT hroot

end

end VPSP.R7LogTailSectionBridgeAtom

#print axioms VPSP.R7LogTailSectionBridgeAtom.abs_bridgeEscapeMovingCutoff_le_one
#print axioms VPSP.R7LogTailSectionBridgeAtom.tendsto_bridgeEscapeMovingCutoff_nat
#print axioms VPSP.R7LogTailSectionBridgeAtom.aestronglyMeasurable_bridgeEscapeMovingCutoff
#print axioms VPSP.R7LogTailSectionBridgeAtom.tendsto_setIntegral_bridgeEscapeMovingCutoff_nat
#print axioms VPSP.R7LogTailSectionBridgeAtom.tendsto_bridgeCriticalActualTail_nat_atTop_zero
#print axioms VPSP.R7LogTailSectionBridgeAtom.R7_total_variation_escape
#print axioms VPSP.R7LogTailSectionBridgeAtom.R7_total_variation_escape_audit12
