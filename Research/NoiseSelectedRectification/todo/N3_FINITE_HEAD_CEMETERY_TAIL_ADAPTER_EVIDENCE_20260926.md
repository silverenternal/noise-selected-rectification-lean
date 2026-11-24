# N3 finite-head cemetery-tail adapter (2026-09-26)

Module: `N3FiniteHeadCemeteryTailAdapter20260926.lean`

`exists_finset_eventually_cemetery_lt_of_observable_tail` composes an eventual
nonnegative cemetery-to-omitted observable domination with the finite-head
omitted-tail interface. For every positive threshold it returns one finite head
whose cemetery observable is eventually below that threshold. This is purely
order-theoretic; physical allocation/image transport remain caller obligations.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadCemeteryTailAdapter20260926.lean
```
