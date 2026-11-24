# G2-2 affine canonical label dimension — blueprint (2026-09-24)

## Atomic question

For the affine-sheet skeleton, can the canonical allocated-slice label be given
the Hausdorff dimension required by the existing area-to-charge theorem,
without presuming a canonical bridge or nonescape witness?

## Lean-facing statement

The skeleton's label type is `Unit`. Set `affineSheetStratumDim _ = 1`; for
arbitrary supplied clean compatibility, ownership, nonescape, nonempty fibre
and child `k`, show the selected canonical label has dimension one.

## Proof and failure gate

The label has type `Unit`, so unfolding the constant function proves the
equality. This only removes the label-dimension equality after a canonical
child is obtained. It proves no nonescape, anchored/canonical containment,
cylinder, density envelope, or charge transport.
