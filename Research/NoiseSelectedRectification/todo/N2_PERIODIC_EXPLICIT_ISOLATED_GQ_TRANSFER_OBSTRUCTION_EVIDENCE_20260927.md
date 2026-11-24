# Isolated chart `G_q` transfer audit

`N2PeriodicExplicitIsolatedInverseDensity20260927` proves an exact change of
variables for the **original disjointified isolated-label physical subunion**.
Its coordinate density is the physical posterior density pulled through
`isolatedCOVChart (x,y) = (x,y(y-1))`; the inverse Jacobian is
`1 / sqrt (1 + 4w₂)`. It also gives the physical isolated likelihood an
`O(ε²)` bound. These statements require `hnonescape`, nonempty zero fibre,
and, for the bound, `0 < ε`.

The premise `hJ` in
`originalSelected_allLabelGq_of_isolatedComparison` concerns a **separate**
charge: the sum of actual isolated-chart `G_q` charges indexed by the original
selected isolated labels. It requires a constant `C` independent of noise
such that this sum is at most `C` times physical isolated likelihood. The
explicit coordinate posterior density supplies no such comparison by itself.
Calling the transported posterior density `J` would change the charge, rather
than establish the requested intrinsic `G_q` comparison.

The Lean theorem `integer_root_chart_gaussian_transfer_obstruction` gives a
concrete obstruction to the direct pointwise comparison. For **every** real
`C` (even negative), some natural `n` has root `(n,1)` and source point
`(n+1/4,1)` satisfying all of the following:

* The source point lies in the explicit upper strip and at distance `1/4`
  from the root, strictly inside the common radius-`1/2` chart ball.
* Its chart image belongs to the explicit image; its inverse Jacobian is `1`.
* `C exp(-((n+1/4)^2)/2) < exp(-(n^2)/2)`.

The last inequality compares precisely the source and root Gaussian factors
at these points. Thus a root-Gaussian-to-source-Gaussian pointwise estimate
with a constant independent of the escaping root cannot follow from the
explicit chart, its Jacobian, and the uniform radius alone. The theorem does
**not** assert that these points belong to the original disjointified owner
cells, nor rule out a different integrated argument using their actual
geometry. Consequently the mixed bridge's `hJ` premise remains open for the
canonical original allocation.

The explicit upper-strip chart is a replacement chart for physical COV. It
is not identified with the original canonical least-grid chart or its
intrinsic `G_q` charge. No canonical chart identity or all-label `G_q`
theorem is claimed here.

Validation: `lake env lean
Research/NoiseSelectedRectification/N2PeriodicExplicitIsolatedGqTransferObstruction20260927.lean`
passes. Both new theorems report only `propext`, `Classical.choice`, and
`Quot.sound` under `#print axioms`.
