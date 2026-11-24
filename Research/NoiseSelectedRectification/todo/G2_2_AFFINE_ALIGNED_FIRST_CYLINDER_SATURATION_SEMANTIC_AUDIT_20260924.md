# G2.2 affine aligned first-cell cylinder saturation semantic audit (2026-09-24)

## Literal-object audit

The Lean module uses the following objects without substitution:

| Role | Literal object |
|---|---|
| physical cell | `P.cell` |
| centre | `(P.R.A.allocation.anchored.center 0 : Plane)` |
| coordinate set | `canonicalOwnedCoordinateSubcell ... centre P.cell` |
| selected chart | the rank-selected chart implicit in that canonical coordinate set |
| normal window | the first projection of that exact coordinate set |
| tangent window | the second projection of that exact coordinate set |

No global-coordinate measure, explicit-global allocation, alternate cell,
alternate centre, or proxy fibre is used in the cylinder interface.

## What is proved

`AffineAlignedFirstNormalTubeCell.center_mem_cell` proves that positivity of
the retained square radius puts the stored centre in the stored square.

`base_mem_alignedNormalWindow` rewrites the canonical coordinate set as the
literal selected rank-chart image and witnesses the base normal coordinate by
that same centre.

`hasAlignedCoordinateRectangularMixing` takes two witnesses in the same
coordinate subcell and constructs a new ambient point with the first global
coordinate of the normal witness and the second global coordinate of the
tangent witness.  Product membership of `affineCoordinateSquare` proves that
the new point is still in `P.cell`.  Two formula lemmas prove that the selected
normal coordinate depends only on the global first coordinate and the
selected tangent coordinate only on the global second coordinate.  The latter
uses the exact horizontal derivative kernel and vertical normal space.

`isCylindricalNormalDomain_of_mixing` converts closure under arbitrary
normal/tangent cross-pair mixing into the exact consumer structure.

`mixing_of_isCylindricalNormalDomain` proves the converse for the same normal
projection.  Therefore `cylinder_iff_rectangularMixing` is an exact obstruction
statement, not merely a sufficient-condition wrapper.

`cylindricalNormalDomain` combines the proved mixing theorem with the typed
middleware, so the `hcylinder` input of the aligned normal-tube consumer is
discharged on the exact stored cell and centre.

## Remaining adjacent input

The charge consumer separately asks for `MeasurableSet normalWindow`.  The
present atom proves the cylinder structure but does not yet prove
measurability of `alignedNormalWindow`; that is a distinct projection/explicit
interval lemma and must remain visible if the cylinder is passed directly to
the consumer.

## Trusted-boundary audit

The focused replay prints only:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorry`, `admit`, or new axiom in the module.
