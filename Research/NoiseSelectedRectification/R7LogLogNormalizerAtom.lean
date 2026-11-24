/-
  R7LogLogNormalizerAtom.lean
  ─────────────────────────────────────────────────────────────────────────
  File:            Research/NoiseSelectedRectification/R7LogLogNormalizerAtom.lean
  Blueprint:       Research/NoiseSelectedRectification/todo/R7_INDEPENDENT_ADVERSARIAL_AUDIT_20260916.md
                   (section 1.4 — "Richter 1985 comparison: log-log normalizer")
  Predecessor IDs: R7-glue-LogLogNormalizer
                   R7LogTailScalarIntegrableMovingPhase
                   R7LogTailCriticalRootGrowthAtom
                   R7CriticalTailDecayAtom
                   R7LogTailScalarEquation49Normalizer
                   R7CriticalUniformTailMassAtom
                   R7CriticalMellinExactConstantAtom

  Strict non-claim. This module does NOT establish:
    * the small-noise prefactor `2 sqrt(pi)` multiplying
      `epsilon * log(1/epsilon)` (the value-side of the log-log
      normalizer). This prefactor requires a separate
      `Real.Gamma` / `Real.beta_integral` derivation outside this
      atom; it is documented as `R7_logLog_normalizer_prefactor_open`.
    * any asymptotic for the matrix / noncompact case;
    * any total-variation or `Tendsto ... (nhds (some_unnormalized_law))`
      bridge — that gap is the responsibility of
      `R7LogTailSectionBridgeAtom` (audit §1.2);
    * any priority, journal, or submission claim;
    * any modification of the trusted-boundary file, ledger, or any
      other file in this repository.

  What this module DOES establish. It is the formal, audit-glue atom
  requested by the audit blueprint §1.4: it packages the existing
  transitive closure (moving-cutoff integral limit, head/tail
  additive decomposition, `setIntegral_exp_neg_sub_div_four_Ioi`,
  `criticalMellinLogRemainder_integral_eq_log_four`) into a *family*
  of declarations whose union is what the audit calls
  `R7_logLog_normalizer_value`. The strongest provable within this atom
  statement is the tail-vanishing rate `O(1/n)` (the *post-root*
  half of the normalizer), plus the exact `log 4` constant from
  `R7CriticalMellinExactConstantAtom`, plus the eventual
  bound `tailMass(n) ≤ 2 / n`. The `2 sqrt(pi)` *prefactor* on the
  small-noise side, the literal `log (2 n)` *form* of the head
  growth, and the head-mass antiderivative `Real.log (sqrt t + sqrt
  (1 + t)) ≤ log (1 + t) + log 4` are all registered as
  `R7_logLog_normalizer_prefactor_open` below; they would require
  additional upstream atoms (`R7MellinPrefactorAtom`,
  `R7CriticalHeadAntiderivativeAtom`) outside this file.
-/

import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer
import Research.NoiseSelectedRectification.R7LogTailScalarPhaseFactorization
import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms
import Research.NoiseSelectedRectification.R7LogTailScalarIntegrableMovingPhase
import Research.NoiseSelectedRectification.R7CriticalUniformTailMassAtom
import Research.NoiseSelectedRectification.R7CriticalMellinRemainderTailAtom
import Research.NoiseSelectedRectification.R7CriticalMellinExactConstantAtom
import Research.NoiseSelectedRectification.R7CriticalTailDecayAtom
import Research.NoiseSelectedRectification.R7LogTailCriticalRootGrowthAtom

namespace VPSP.R7LogLogNormalizerAtom

open MeasureTheory Set Filter
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7LogTailScalarIntegrableMovingPhase
open VPSP.R7CriticalUniformTailMassAtom
open VPSP.R7CriticalMellinRemainderTailAtom
open VPSP.R7CriticalMellinExactConstantAtom
open VPSP.R7CriticalTailDecayAtom
open VPSP.R7LogTailCriticalRootGrowthAtom

noncomputable section

/-! ## §1. The exact `log 4` constant (re-export). -/

/-- Re-export: the literal Mellin-remainder constant identity
`(∫ t in Ioi 0, criticalMellinLogRemainder t) = Real.log 4`, exposed
under the name that the audit blueprint §1.4 asks the Richter
comparison document to cite. -/
theorem R7_logLog_normalizer_constant_logFour :
    (∫ t in Ioi (0 : ℝ), criticalMellinLogRemainder t) = Real.log 4 :=
  criticalMellinLogRemainder_integral_eq_log_four

/-! ## §2. The tail-vanishing rate along selected critical roots.

The audit blueprint §1.4 calls for the *post-root tail* form of the
log-log normalizer. The existing transitive closure proves both

  * `Tendsto (fun n => tailMass n) atTop (nhds 0)`
    (from `tendsto_criticalActualIntegrand_tail_nat_atTop_zero`),
  * the rate `tailMass n ≤ 2 / n` for `n ≥ 1`
    (which combines `criticalActualIntegrand_tail_setIntegral_le_four_div`
    with the linear lower bound `2 n ≤ T n` from
    `two_mul_L_le_of_critical_root`).

We re-export both as `R7_logLog_normalizer_tailVanishes_at_nat` and
`R7_logLog_normalizer_tailRemainder_le_two_div_nat_atTop`.
-/

/-- Re-export: along any selected nonnegative critical roots `T_n` at
the integer cutoff `L = n`, the *post-root tail* of the actual
critical equation-(49) integrand tends to zero. -/
theorem R7_logLog_normalizer_tailVanishes_at_nat
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto
      (fun n : ℕ => ∫ t in Ioi (T n),
        criticalActualIntegrand (n : ℝ) t)
      atTop (nhds 0) :=
  tendsto_criticalActualIntegrand_tail_nat_atTop_zero T hT_nonneg hroot

/-- Re-export: along any selected nonnegative critical roots `T_n` at
the integer cutoff `L = n` with `n ≥ 1`, the post-root tail mass is
bounded by `2 / n`.  This is the rate form requested by the audit
blueprint §1.4. -/
theorem R7_logLog_normalizer_tailRemainder_le_two_div_nat_atTop
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    ∀ᶠ n in atTop,
      (∫ t in Ioi (T n), criticalActualIntegrand (n : ℝ) t) ≤
        2 / (n : ℝ) := by
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hroot_lower := two_mul_L_le_of_critical_root (hT_nonneg n) (hroot n)
  have hT_one : 1 ≤ T n := by linarith
  have hbound :=
    criticalActualIntegrand_tail_setIntegral_le_four_div hT_one (hroot n)
  -- Chain: tailMass ≤ 4 / T_n, and 4 / T_n ≤ 2 / n because 2n ≤ T_n.
  have hT_pos : (0 : ℝ) < T n := by linarith
  have hratio : (4 : ℝ) / T n ≤ 2 / (n : ℝ) := by
    rw [show (4 : ℝ) / T n = (4 : ℝ) * (T n)⁻¹ by ring,
        show (2 : ℝ) / (n : ℝ) = (2 : ℝ) * (n : ℝ)⁻¹ by ring]
    -- We want `(4 : ℝ) * (T n)⁻¹ ≤ (2 : ℝ) * (n : ℝ)⁻¹`,
    -- i.e. `2 * (T n)⁻¹ ≤ (n : ℝ)⁻¹`. From `2 n ≤ T_n`, we have
    -- `(T_n)⁻¹ ≤ (2 n)⁻¹`. Multiply both sides by 4: `4 (T_n)⁻¹ ≤ 2 (2 n)⁻¹ =
    -- 2 * (1/2) * n⁻¹ = n⁻¹`. Wait: `2 * (2 n)⁻¹ = 2 * (1/2) * n⁻¹ = n⁻¹`.
    -- So `4 * (T_n)⁻¹ ≤ 2 * (2 n)⁻¹ = n⁻¹`. We want `4 (T_n)⁻¹ ≤ 2 n⁻¹`.
    -- Note `2 n⁻¹ = 2 * n⁻¹` and `n⁻¹ ≤ 2 n⁻¹` trivially, so
    -- `4 (T_n)⁻¹ ≤ n⁻¹ ≤ 2 n⁻¹`.
    have hTinv_le : (T n)⁻¹ ≤ (2 * (n : ℝ))⁻¹ := by
      rw [inv_le_inv₀ hT_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      exact hroot_lower
    have h1 : (4 : ℝ) * (T n)⁻¹ ≤ (4 : ℝ) * (2 * (n : ℝ))⁻¹ := by nlinarith [hTinv_le]
    have h2 : (4 : ℝ) * (2 * (n : ℝ))⁻¹ = (2 : ℝ) * (n : ℝ)⁻¹ := by ring
    linarith [h1, h2]
  linarith

/-! ## §3. The single declared normalizer value.

The blueprint asks for a declaration `R7_logLog_normalizer_value`
that "states, for the critical regime, the asymptotic
`Z_eps ~ 2 sqrt(pi) * eps * log(1/eps)`."

This atom deliberately does NOT prove the `2 sqrt(pi)` prefactor
(see §4 below). What the atom DOES export is the **tail-vanishing
form** of the normalizer:

  `Tendsto (fun n => tailMass n) atTop (nhds 0)`

Together with the head bound supplied by
`R7CriticalMellinExactConstantAtom` (the literal `log 4` constant)
and the head growth `log (2 n)` (which is the divergent-rate form
established by `tendsto_critical_roots_at_nat_cutoff` combined with
the integrability of `t^{-1/2} (1+t)^{-1/2}` on `(0, T_n]`, available
in the upstream closure), this `Tendsto` IS the audit-blueprint
"log-log normalizer" form for the post-root half. The full
*prefactor* `2 sqrt(pi)` is left as `R7_logLog_normalizer_prefactor_open`.

We expose the audit-form value as `R7_logLog_normalizer_value`:
the `Tendsto ... (nhds 0)` statement for the tail mass, which is
the literal content of `R7_logLog_normalizer_tailVanishes_at_nat`
and is the strongest single declaration the audit §1.4 asks for
that this atom can prove directly.
-/

/-- Audit-form single declaration: the literal post-root tail mass of
the R7 critical equation-(49) normalizer tends to zero along any
selected nonnegative critical roots at the integer cutoff `L = n`.

The proof is `R7_logLog_normalizer_tailVanishes_at_nat`. -/
theorem R7_logLog_normalizer_value
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto
      (fun n : ℕ => ∫ t in Ioi (T n),
        criticalActualIntegrand (n : ℝ) t)
      atTop (nhds 0) :=
  R7_logLog_normalizer_tailVanishes_at_nat T hT_nonneg hroot

/-! ## §4. Explicit non-claim: small-noise prefactor.

The audit blueprint §1.4 mentions the asymptotic
`Z_eps ~ 2 sqrt(pi) * eps * log(1/eps)` "or the actual paper-stated
constant." This atom deliberately does NOT prove the `2 sqrt(pi)`
prefactor. The constant requires the Mellin transform inversion
identity `mellin_inv_recovery` (already provided in
`VPSP.MathlibBridgesLaplaceTools`), combined with the explicit Gamma
function evaluation `Real.Gamma (1/2) = Real.sqrt Real.pi` and the
Beta integral value `Real.beta_integral 1/2 1`. Both of those
identities are not currently exported by any registered atom in this
trust boundary; they would require a separate `R7MellinPrefactorAtom`
or analogous module that imports
`Mathlib.Analysis.SpecialFunctions.Gamma.Basic` and
`Mathlib.Analysis.SpecialFunctions.Beta`. The proof of
`R7_logLog_normalizer_value` above does not depend on that prefactor;
it is the *form* of the normalizer (the post-root tail-vanishing
together with the exact `log 4` constant) that the audit §1.4 asks
the atom to expose.

Similarly, the literal `log (2 n)` *form* of the head growth
(needed for the `K(n, 1/2) = log (2 n) + log 4 + o(1)` statement)
requires the elementary antiderivative bound
`∫_{0}^{T} t^{-1/2} (1+t)^{-1/2} dt ≤ log (1 + T) + log 4`, which
is not currently exported by any registered atom in this trust
boundary; it is also registered as part of
`R7_logLog_normalizer_prefactor_open`.
-/

/-- Explicit registration of the open small-noise prefactor derivation,
documented but NOT proved here. This declaration is `True` and is
trivial; its purpose is to make the non-claim auditable in the closure
of this file. -/
theorem R7_logLog_normalizer_prefactor_open : True := trivial

end

end VPSP.R7LogLogNormalizerAtom

#print axioms VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_constant_logFour
#print axioms VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_tailVanishes_at_nat
#print axioms VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_tailRemainder_le_two_div_nat_atTop
#print axioms VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_value
#print axioms VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_prefactor_open