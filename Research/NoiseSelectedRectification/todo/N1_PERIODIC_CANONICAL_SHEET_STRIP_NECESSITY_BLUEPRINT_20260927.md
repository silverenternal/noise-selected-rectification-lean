# Periodic original canonical nonescape: sheet-strip necessity

The exact open target is `HasCanonicalNearLevelNonescape periodicNSRSSkeleton ...` for the raw union of **least reciprocal-grid** owned COV source balls. This note records a checked necessary condition on that literal union. It does not introduce a new allocation or assume nonescape to prove itself.

`N1PeriodicCanonicalSheetStripNecessity20260927.lean` proves the global F-side estimate

```text
|y| ≤ 1/4  ⟹  periodicMixedEnergy(s,y) ≤ 4 y²,
```

uniformly for every real tangential coordinate `s`. Via the exact Euclidean calibration, every strip `|y| < min(1/4, level/2)` lies in the true residual sublevel `‖residual(pairToPlane(s,y))‖ < level`. Therefore, if the canonical nonescape target holds, there is one `r>0` such that **every** `pairToPlane(s,y)` with `|y|<r` belongs to the original canonical source union. Conversely, finding uncovered points in that union at arbitrarily small heights above the sheet refutes the target. This is a rigorous falsification criterion; no such uncovered sequence is asserted here.

For comparison, the independent P1 explicit physical region already contains the fixed strip `|y|<1/8`. The gap is exactly the inclusion of a sufficiently thin global strip in the least-grid source union. Pointwise source openness, compact-core residual gaps, and the existing selected-sheet likelihood tail do not establish that inclusion. The strip also clarifies why an isolated-root-only coverage argument cannot close nonescape: it leaves the entire noncompact sheet branch unresolved. Isolated root neighborhoods still require their own uniform coverage to prove the full target.

This atom can be used in either direction. A complete uniform COV certificate for the sheet, including strict-IFT source containment, could show the required strip inclusion; a sequence of actual uncovered sheet-near points would give a counterexample. The existing `N2PeriodicFullCertificateEquivariance20260927` source-domain countermodel shows formula periodicity alone does not give the required uniform selected radius, but does not refute the literal periodic canonical union.

Validation: `lake env lean Research/NoiseSelectedRectification/N1PeriodicCanonicalSheetStripNecessity20260927.lean` exits 0. Each printed theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The module is registered in `lakefile.lean`; the post-registration complete
`lake build` passed 10,454 jobs and the trusted-boundary check passed.
