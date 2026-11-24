# N1 → G2 affine selected live-density restriction evidence (2026-09-24)

Registered module:
`G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924.lean`.

The kernel-checked theorem
`exists_affineSelected_square_canonical_weightedProductTransport_liveDensity_eq_seed`
consumes the external selected-source equality for `rho`.  It obtains the
literal `cell = affineSquareAmbientPullback ... δ` and its weighted
RN/product transport from
`exists_affineSelected_square_canonical_weightedProductTransport`, then
rewrites its Euclidean selected source using
`euclideanRankSelectedProductChart_source` and applies that premise on the
same cell.

Focused check:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924.lean
```

passed.  Its `#print axioms` output contains only `propext`,
`Classical.choice`, and `Quot.sound`.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  The registered target build completed
8,847 jobs, and the fresh trusted-boundary replay completed with 14,699 VPSP
declarations.  `git diff --check` also passed.  This is a registration/boundary
check, not a claim that unrelated concurrently modified modules have been
independently audited.

The equality producer remains blocked exactly as recorded in the companion
audit.  This result is conditional middleware, not a live-density
identification or a G2-2 tail/posterior closure.
