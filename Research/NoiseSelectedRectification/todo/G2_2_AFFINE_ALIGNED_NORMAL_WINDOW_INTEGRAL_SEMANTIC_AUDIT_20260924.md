# Affine aligned normal-window integral — independent semantic audit (2026-09-24)

Status: `passed` for the local measurability and finite-integral atom after a
fresh focused replay.  This audit does not promote the normal-tube consumer or
the global G2 row.

## Literal-object check

The integration domain in
`G2_2AffineAlignedNormalWindowIntegral20260924.lean` is literally

```text
G2_2AffineAlignedFirstCylinderSaturation20260924.alignedNormalWindow P
```

whose definition is

```text
{a | ∃ t, (a,t) ∈ alignedCoordinateSubcell P}.
```

The module neither defines a replacement window nor proves the claim by
changing the domain to a metric ball.  The same existential projection occurs
in `isOpen_alignedNormalWindow`, `measurableSet_alignedNormalWindow`, and both
normal-integral bounds.

The containing set `alignedNormalBoundingBall P` is a different object.  Its
centre is the literal base normal coordinate

```text
derivativeRangeProjection (fderiv ℝ forward center) (forward center)
```

and its radius is the radius of the exact certified area window already stored
by `P.window`.  The theorem
`alignedNormalWindow_subset_boundingBall` proves only inclusion.  No equality
between the projected window and this closed ball is claimed.

## Measurability and finite-volume check

The measurability proof does not rely on the false general statement that a
measurable projection is measurable.  It proves more structure:

1. `P.cell` is open as the preimage of the literal open global-coordinate
   square under the continuous global coordinate;
2. `P.window.criterion.square_subset_selectedSource` lets the selected partial
   homeomorphism map this open cell to an open chart image;
3. the exact `WithLp.toLp` image identity transports openness to the same
   `alignedCoordinateSubcell P`;
4. the product first projection is open, so the literal existential normal
   projection is open and hence Borel.

For finite volume, an element of the projected window retains its tangent
witness in the same coordinate subcell.  The exact chart-image identity puts
the corresponding `WithLp` pair in the stored certified area ball.
`WithLp.dist_fst_le` then gives membership in `alignedNormalBoundingBall P`.
Finite-dimensional Haar volume of that closed ball is below `∞`, and measure
monotonicity yields the required finite bound for the literal window.

## Envelope and downstream handoff

The local envelope is the intrinsic centred Gaussian

```text
affineAlignedNormalEnvelope P a =
  ENNReal.ofReal (exp (-‖a - affineAlignedNormalCenter P‖² / 2)).
```

The file proves measurability, the pointwise bound by one, its integral bound
on the exact projected window, and the same bound after multiplication by an
arbitrary constant.  This is sufficient typed middleware for a later theorem
to identify and rescale the coupled-envelope normal factor.

It is not definitionally the scaled envelope in
`G2_2AffineAlignedCoupledEnvelopeMiddleware20260924`.  That module must prove
the zero-fibre centre identification and scalar/intrinsic envelope equality
before consuming the constant-rescaling theorem.  This audit does not infer
that bridge from matching formulas.

## Kernel evidence

Fresh command:

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineAlignedNormalWindowIntegral20260924.lean
```

Result: exit code `0`.  The six printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.  A
deprecated multiplication-monotonicity call found during the audit was
replaced before the final replay.

## Scope boundary

This atom proves neither live-density domination, the physical inverse-COV
identity, nor the final cell-to-slice-charge inequality.  In particular it
does not justify substituting a raw/global frozen seed for the selected live
density, and it does not by itself close the aligned normal-tube theorem.
