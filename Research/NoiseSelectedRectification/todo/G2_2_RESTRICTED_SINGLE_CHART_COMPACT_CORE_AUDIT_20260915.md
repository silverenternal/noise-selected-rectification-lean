# G2-2 restricted single-chart compact-core audit

Date: 2026-09-15

Status: **passed for an already-derived full rectangle atom; blocked for an
allocated-cell relative-coarea atom.** This record does not update a parent
gate, add a hypothesis wrapper, or claim an allocated-cell estimate.

## Narrow target checked

The only target considered here is one literal-stratum point in one
F-derived inverse chart, restricted to one compact normal x tangent closed
ball. It is deliberately smaller than a global coarea statement and than an
estimate for an arbitrary Borel allocated cell.

The current source already proves exactly this usable local atom:

```text
P2ActualPhysicalChargePrelude.
  exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry
```

From `HasCleanStratumCompatibility`, `HasLocalStratumOwnership`, a
`GaussianPriorCompatibility`, and `x in data.stratum alpha`, it derives a
radius `r > 0`. With `Xi` the F-derived Euclidean product inverse chart and
`p0` its coordinate of `x`, it returns the full coordinate rectangle

```text
C = WithLp.ofLp preimage
      (closedBall p0.fst r x closedBall p0.snd r).
```

It derives, rather than assumes:

1. positivity and integrability of the literal Hausdorff slice charge on
   `actualZeroSlice '' closedBall p0.snd r`;
2. compactness and Borel measurability of `C`;
3. containment in the selected chart target and agreement of `Xi` with the
   chart inverse, including `ContDiffAt` on `C`; and
4. the eventual bound

```text
integral_(Xi '' C) residualGaussianLikelihood / epsilon^normalRank
  <= (2*pi)^(normalRank/2) * (2*charge).
```

Thus the compact-core, single-chart mass-to-literal-Hausdorff calculation is
not a missing Lean theorem. It has a full normal-window x selected tangent
cell by construction, so its section-control witness is genuinely derived.

## Why it cannot be applied to the promoted allocation

The promoted cells are the fixed least-index Borel family
`nearLevelCanonicalAllocatedCell`. Existing interfaces derive only source
containment, Borelness, disjointness, raw chart COV, and Borel normal/tangent
sections. They do not derive any of the following for a cell or a finite head:

```text
cell = Xi '' Bhat
Bhat subset N x T0
T0 = {t | (a0,t) in Bhat}
one-time charge(T0) accounting under reassembly.
```

`P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope`
shows that `Bhat subset N x T0` is sufficient for the product integral
calculation. It is not an NSR-S derivation of that containment. The finite
source-head rectangle refinement likewise reassembles only the part covered
by caller-supplied rectangles; it has no theorem that makes the omitted
allocated mass null or residual-gapped.

## Finite boundary

Already in one product chart `R x R`, take the base normal coordinate to be
zero and let

```text
U0 = (-2,2) x (-1,1)
U1 = (-1,1) x (-3,3)
D1 = U1 minus U0.
```

Then `D1` contains `(-1,1) x (1,2)`, hence has positive ambient volume, but
its literal zero trace is empty. It cannot be represented as a
section-controlled set with its own base section: if
`D1 subset N x T0` and `T0` is empty, the checked theorem
`empty_baseSection_forces_empty_of_sectionControlled` gives `D1 = empty`.

This is the finite failure mode of least-index disjointification. The general
formal guard is
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`, which
rules out a positive physical mass bound by the charge of an empty own slice.
It rules out only the attempted inference from current allocation facts; it
does not rule out a future geometry-linked redistribution that derives a
normal-saturated base partition.

## Disposition

No `P2RestrictedRelativeCoareaAtom.lean` wrapper is added. A theorem whose
new substantive premise were a supplied product containment, section control,
or single-use charge map would merely restate the open G1-2 bridge. The next
admissible theorem must derive a finite chartwise normal-saturated
redistribution from the NSR-S allocation data, then compose it with the
already-proved compact-core atom above.

## Replay

The following commands passed from the repository root on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalChargePrelude.lean
lake env lean Research/NoiseSelectedRectification/P2ProductSectionDomination.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteSourceHeadRectangleRefinement.lean
```

All printed transitive axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound` (the empty-section theorem omits
`Classical.choice`).
