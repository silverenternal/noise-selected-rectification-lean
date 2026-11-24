# N3 finite-head omitted-cell plus cemetery assembly (2026-09-26)

Lean artifact: `P2N3FiniteHeadComplementAssembly20260926.lean`.

The theorem `boundedLipschitzConverges_of_finite_head_omitted_and_cemetery`
assembles bounded-Lipschitz convergence from cellwise limits without requiring
that the complement of an individual cell lie in the promoted cemetery.  For
each bounded-Lipschitz test and finite head `H`, the caller supplies

```
dist(fullObservable, H.sum cell) ≤ omitted H + cemetery
```

on a punctured-neighbourhood.  The omitted-head term is made small by choosing
a common finite head (with the target-law finite-head comparison), while the
nonnegative cemetery term tends to zero.  The existing common-cell assembly
then yields `BoundedLipschitzConverges`.

This is a conditional analytic glue theorem.  It does not manufacture the
omitted-head bound, cemetery containment, cellwise limits, allocation-image
identification, or any normal/Hausdorff transport statement.  Those remain
caller obligations in N2/N3.

Validation: focused Lean compile and trusted-boundary import; no `sorryAx` in
the theorem declaration.  The declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`.
