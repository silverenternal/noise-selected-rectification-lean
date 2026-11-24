# Evidence: normalized intrinsic cylinder budget

Authoritative implementation:

`Research/NoiseSelectedRectification/N1AffineNormalizedIntrinsicCylinderBudget20260924.lean`

Claims implemented:

1. normalized full-cylinder probability bounded by the zero-fibre intrinsic
   measure times the registered finite-window constant, divided by `pi`;
2. the same bound uniformly for every finite set of literal pair owners;
3. the corresponding exact standard-Gaussian interval probability bound.

The implementation contains no `sorry`, `axiom`, or `admit`.  The root serial
focused replay passed, with printed dependencies exactly `propext`,
`Classical.choice`, and `Quot.sound`.  The module is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`; the registered build
completed 9,994 jobs and the transitive trust audit checked 16,341 VPSP
declarations.  Status: `passed_scoped; registered`.
