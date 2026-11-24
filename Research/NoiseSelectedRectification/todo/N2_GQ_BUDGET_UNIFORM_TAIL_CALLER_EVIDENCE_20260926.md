# N2 Gq-budget uniform-tail caller evidence (2026-09-26)

## Lean artifact

`N2GqBudgetUniformTailCaller20260926.lean` proves
`exists_finset_uniform_normalized_tail_lt_of_gq_budget`.

The theorem composes the registered
`physicalSpec_of_gq_budget_of_normalized_domination` constructor with the
existing `Spec` uniform-tail theorem.  Given the intrinsic repeated-label
owner budget, positive finite profile scale, measurable physical likelihood,
and explicit a.e. normalized domination, it produces one finite head that
controls the normalized physical tail for every positive noise level below the
common cutoff.

## Boundary

This is a caller-level composition.  It does not prove the normalized
physical domination, chart/image identification, Hausdorff transport, or
allocation-specific likelihood estimate.  Those remain the active N2/N3
obligations and are not hidden by the composition.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/N2GqBudgetUniformTailCaller20260926.lean
```

passes with only the standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`) and no `sorryAx`.
