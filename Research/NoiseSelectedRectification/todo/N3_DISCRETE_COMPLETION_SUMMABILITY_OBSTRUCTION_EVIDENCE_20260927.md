# N3 discrete completion summability obstruction evidence (2026-09-27)

## Claim

A discrete completion defect can be consumed by a countable observable or finite-head exchange only after an eventual `Summable` majorant (or equivalent summable envelope) is supplied. Pointwise nonnegativity and a uniform bound do not imply this interface.

## Formal witness

`N3DiscreteCompletionSummabilityObstruction20260927.lean` proves `bounded_nonnegative_does_not_force_summable`: there is no theorem which, for every `M : ℕ → ℝ`, derives `Summable M` solely from `0 ≤ M i` and `M i ≤ 1`. The counterexample is the constant-one sequence; `Summable (fun _ : ℕ => (1 : ℝ))` contradicts `summable_const_iff`.

## Scope

This is an interface-level obstruction for the abstract discrete observable consumer. It does not contradict the existing literal periodic root-label `ℓ¹` theorem, whose proof supplies the summable aggregate majorant `isolatedAggregateMajorant`, nor does it concern ambient physical total variation, physical coarea, or canonical source transport. The existing conditional scalar completion defect remains proved; a stronger generic consumer must expose an explicit eventual summable envelope.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N3DiscreteCompletionSummabilityObstruction20260927.lean` passed.
- Printed axioms: `propext`, `Classical.choice`, `Quot.sound` only.
- No `sorry`, custom axiom, or opaque source is used.
