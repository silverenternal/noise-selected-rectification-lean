# G1-2 finite componentwise Euclidean inverse-window evidence

Date: 2026-09-15

Status: **passed as the strongest finite common-radius consequence of the
current NSR-S local inverse-chart APIs; insufficient for a common physical
normal window or overlap redistribution.**

## Atomic target

For a nonempty finite head of actual literal-stratum centres, determine
whether the existing local inverse-chart interfaces derive any common-window
information without postulating the missing saturated allocation or section
control.

The target was deliberately limited to a statement meaningful for the
dependent coordinate types at distinct centres:

```text
one scalar r > 0
  valid in every selected centre's own Euclidean range x kernel chart.
```

It is not meaningful to call those dependent target spaces one literal
common normal set without an independently derived normal-bundle
identification or transition maps.

## New kernel-checked theorem

`P2NSRSFiniteOwnedEuclideanInverseWindows.lean` adds

```lean
exists_common_pos_radius_owned_euclideanLocalInverseBalls
```

Given `centres : kappa -> NSRSAmbient d`, literal stratum labels, and a
nonempty `Finset` head, it chooses the already-derived radius from
`exists_owned_euclideanLocalInverseBall` at each centre and takes the finite
infimum.  The returned `r > 0` has, for every selected centre, all three
genuine properties on its own `Metric.ball q0 r`:

1. the ball lies in the actual Euclidean IFT chart target;
2. the strict Euclidean local inverse equals that chart's inverse; and
3. its zero normal-coordinate slice recognizes the labelled literal stratum.

Thus the result is not a wrapper around caller-supplied window data.  Its
only inputs are the live `HasCleanStratumCompatibility`,
`HasLocalStratumOwnership`, literal centre membership, and a finite head.

## API audit and falsification boundary

The per-centre source is
`P2NSRSEuclideanProductOwnership.exists_owned_euclideanLocalInverseBall`.
It itself intersects the actual owned inverse-product region with the
eventual equality supplied by the strict inverse theorem.  The new result
only performs the valid finite-radius operation; no saturation, allocation,
measure, or coarea witness appears in its statement.

The proposed stronger conclusion that two selected charts have one common
coordinate **set** or agree as maps on an ambient overlap is false at the
present API level.  The finite test is the affine submersion

```text
F(s,n) = n, target = 0,
x_0 = (0,0), x_1 = (1/2,0).
```

Both points lie on the same zero fibre.  Their tangent coordinates are
centred at different base points, so the two inverse maps differ by tangent
translation under the natural coordinate identification.  Their small
physical chart images can overlap, but equality at the same coordinate value
does not follow.  The current NSR-S skeleton has no transition-map,
normal-bundle trivialisation, or selected ambient-overlap map from which that
stronger assertion could be derived.

Likewise, a componentwise radius says nothing about physical cells being
normal-saturated, disjoint, or reassembling an allocated ambient head.  The
finite least-index countermodel in
`G1_2_FINITE_SATURATED_ALLOCATION_BLUEPRINT_AND_COUNTERMODEL_20260915.md`
therefore still applies.  This atom must not be composed as a replacement for
the missing redistribution/section-control witness.

## Gate and manuscript consequence

This advances only a local finite-chart predecessor: a later construction
may use one scalar radius after it has separately derived compatible chart
components and a measurable physical allocation.  It does not alter the
R7/R4 manuscript, source-comparison, or journal-fit gate, and it does not
close G1-2 or G2-2.  Under the current fastest-submission directive, it is
recorded as a bounded dependency audit rather than a publication claim.

The route would be narrowed/retired as a bridge candidate unless a later
atom derives all of: explicit transition/overlap maps where needed, a common
physical normal window on each component, Borel base allocation, and exact
or a.e. ambient reassembly with single-use charge accounting.

## Reproduction

From `/home/hugo/codes/noise-selected-rectification-lean` on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteOwnedEuclideanInverseWindows.lean
lake build Research.NoiseSelectedRectification.P2NSRSFiniteOwnedEuclideanInverseWindows
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused declaration and the registered build report only `propext`,
`Classical.choice`, and `Quot.sound`.  The registered module build passed
2959 jobs.  The trusted-boundary replay checked 11188 `VPSP` declarations.
