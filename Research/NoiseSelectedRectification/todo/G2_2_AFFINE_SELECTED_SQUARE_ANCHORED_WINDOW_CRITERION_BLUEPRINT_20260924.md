# G2-2 selected-square / anchored-window criterion blueprint (2026-09-24)

## Atomic target

Fix one literal affine anchored allocation `A`, label `i`, retained common
inverse window `W`, and the selected square centred at `A.center i`.  Prove
the two fields required by
`AffineSelectedFootprintCommonWindowAlignment W cell` without changing the
centre, cell, chart, actual-slice map, or label:

1. every point of the canonical base footprint has frozen coordinate in
   `W.window`;
2. its image under the same `actualZeroSlice` lies in
   `canonicalOwnedPhysicalBase (ambientCell i)`.

## Literal producers

The existing selected-square construction already supplies a canonical COV
certificate, local-source containment, and selected-source containment.  Two
label-sensitive facts must additionally be retained:

* the selected-chart image of this same square is contained in `W.window`;
* the physical base of this same square is contained in the physical base of
  `ambientCell i`.

For the first fact, it is enough that `W.window` is a neighbourhood of the
frozen base coordinate.  Continuity of the exact Euclidean selected
coordinate and the existing positive-square construction then produce a
smaller selected/canonical square whose whole selected-chart image lies in
`W.window`.  Positive closed-ball windows satisfy this neighbourhood premise.

For a footprint point `t`, exact canonical/Euclidean coordinate
identification puts `affineAnchoredFrozenCoordinate A i t` in the selected
chart image of the square.  The first retained fact therefore puts it in the
window.  Physical-base incidence gives a zero-fibre witness `z` in the same
square.  Chart injectivity and inverse agreement identify
`actualZeroSlice ... t = z`; the second retained fact then gives same-index
physical-base incidence.

## Consumer

Construct `AffineSelectedFootprintCommonWindowAlignment`, then use the
existing alignment middleware to prove the literal selected-square footprint
is contained in `tangentCell i`.

## Failure gate

Countable union coverage does not imply either set is contained in one fixed
label.  If the two label-sensitive facts are absent, this atom remains
conditional.  In particular, the existing two-point countermodel in
`G1_2AffineSingleChildSelectorObstruction20260924` prevents promotion of a
single-label conclusion from cover and disjointness alone.
