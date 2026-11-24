# G2 periodic isolated local refinement evidence

Status: **completed local F-to-P1 containment atom**.

`P2NSRSPeriodicIsolatedLocalRefinement.lean` proves that for each integer
isolated root `n`, there is an `r > 0` for which the image of the closed ball
at the F-derived Euclidean local-inverse coordinate centre is contained in
the literal P1 box `periodicIsolatedTube n`, transported back to `Plane` by
`planeToPair`.

The proof is geometric and contains no new premise: the strict inverse
theorem gives continuity of the F-local inverse and its exact centre value;
the P1 box is open and contains the same isolated root; the preimage
neighbourhood yields an open ball, which is shrunk to a closed ball.

This resolves the minimal definition-compatibility question.  It does not
yet give an equality with a P1 box, a uniform radius in `n`, a cover of every
P1 box by finitely/countably selected F-local images, a product
normal-times-tangent rectangle, or a physical-mass-to-live-slice-charge
comparison.  The latter requirements remain the bridge needed to combine the
periodic physical tail with the NSR-S intrinsic budget.

Verification is recorded in
`G2_PERIODIC_ISOLATED_LOCAL_REFINEMENT_CHECK_20260914.log`; the axiom report
contains only `propext`, `Classical.choice`, and `Quot.sound`.
