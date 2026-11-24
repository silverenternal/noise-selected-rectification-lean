# N2 separate physical-majorant budget bridge (2026-09-26)

`N2SeparatePhysicalMajorantBudgets20260926.lean` proves
`exists_finset_uniform_separate_majorant_tail_lt`.  It accepts two distinct
finite ENNReal cell budgets, one for each noise-dependent restricted family,
forms their pointwise sum envelope, and extracts one finite index head on which
the sum of both tails is below any positive threshold.  The proof uses
`ENNReal.tsum_add` and the existing one-budget shared-head theorem; it does not
assume either envelope is the other, nor does it identify physical chart
images.

This is an analytic aggregation middleware atom.  Measurability, cell
containment, domination, Hausdorff/coarea transport, and epsilon-dependent
physical construction remain caller obligations.  It therefore does not close
`N2_EPSILON_PHYSICAL_TRANSPORT` or `N2_COMMON_PHYSICAL_GQ_MAJORANT`.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SeparatePhysicalMajorantBudgets20260926.lean
```

passes with only the standard `#print axioms` report (`propext`,
`Classical.choice`, `Quot.sound`).
