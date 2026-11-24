# N2 finite compact-head uniform-tail specialization (2026-09-26)

`N2FiniteCompactHeadUniformTail20260926.lean` proves
`exists_finset_uniform_normalized_tail_lt_and_compact_head`.

Given a typed physical `Spec`, arbitrary subcells `E ε i ⊆ P.cell i`, and
the explicit premise that every `P.cell i` is compact, the existing common
finite-head normalized-tail theorem returns a single finite `head` such that
the normalized complement tail is below any positive `δ`; the same `head`
has compact cell union.  This packages the bounded/finite compact-head route
without claiming that the current promoted allocation cells are compact.

The theorem is a conditional N2 bridge.  It does not prove cell compactness,
physical image identification, Hausdorff/coarea transport, or nonlinear
epsilon-dependent domination.  Those remain caller obligations.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2FiniteCompactHeadUniformTail20260926.lean
```

passes with only `propext`, `Classical.choice`, and `Quot.sound`.
