# G1-2 periodic explicit-owner positive evidence

Date: 2026-09-15

Status: **passed for the displayed periodic isolated witness only; it does
not close G1-2 or G2-2.**

## Checked positive theorem

`P2NSRSPeriodicIsolatedExplicitOwnerTail.lean` packages a genuine physical
owner construction for the isolated branches of

```text
F(x,y) = (y sin(pi x), y(y-1)).
```

For the concrete integer enumeration `n_i`, owner `i` is the literal,
pairwise-disjoint physical box

```text
((n_i - 1/4, n_i + 1/4) x (1/2, 3/2)).
```

The new equality

```text
periodicIsolatedTube n
  = periodicIsolatedTubeCoordinate n ''
      ((-1/4,1/4) x (-1/2,1/2))
```

gives exact section control in one common explicit product coordinate.  The
translation has the already checked unit-Jacobian COV identity.  The owner
boxes are Borel and pairwise disjoint, so no least-index disjointification
creates an empty own slice in this model.

For every positive `epsilon`, the checked physical charge is

```text
integral_{owner i} posteriorDensity_epsilon
 <= exp(1/32) * periodicIsolatedGaussianBudget(i) * 4*pi*epsilon^2,
```

and `periodicIsolatedGaussianBudget` is summable.  Hence the literal
countable owner union has the corresponding `O(epsilon^2)` mass bound.  This
is an actual ambient-COV/tail statement, not a formal list of local bounds.

The same source also contains `periodic_explicitOwner_has_Flocal_seed`: at
each root, an F-derived rank-selected local-inverse closed-ball image lies in
that owner's physical box.  Its radius is pointwise.

It additionally proves
`exists_periodic_isolatedFiniteHead_common_Flocal_radius`: for every nonempty
finite `Finset` of isolated integer roots, one positive scalar radius works
in every member's own F-derived Euclidean inverse chart.  On those balls the
strict local inverse equals the owned chart inverse and its literal stratum
is recognized by the zero normal coordinate.  This is derived from the
periodic skeleton's actual clean-compatibility and ownership witnesses plus
the finite minimum construction; no common-radius hypothesis is supplied.

## Exact boundary

The product coordinate in the owner theorem is the explicit translation
coordinate of this periodic map.  It is not identified with the general
rank-selected local inverse.  In particular, the theorem does **not** prove
any of the following:

* a uniform F-derived inverse radius across all roots.  The periodic germ
  transport and coordinate isometry give `forall n`, an eventual equality,
  but the available proof gives no neighborhood radius independent of `n`;
* a derivation of this owner family from arbitrary NSR-S allocation data;
* equality or domination between the Gaussian branch coefficient and the
  live closed-grid Hausdorff `G_q` budget; or
* a general cross-cell physical/Hausdorff tail bridge.

Thus it is a narrow counterweight to the generic allocation obstructions:
extra model geometry can supply exact physical ownership and a summable
ambient charge, but the current general hypotheses do not derive the needed
structure.

## Reproduction

From `/home/hugo/codes/noise-selected-rectification-lean`:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicIsolatedExplicitOwnerTail.lean
lake build Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedExplicitOwnerTail
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused replay passed.  The registered build passed all 8771 units.  The
first boundary invocation was started concurrently with the build and failed
only because the new object file had not yet been written.  The sequential
replay after that build passed and checked 11296 `VPSP` declarations.
