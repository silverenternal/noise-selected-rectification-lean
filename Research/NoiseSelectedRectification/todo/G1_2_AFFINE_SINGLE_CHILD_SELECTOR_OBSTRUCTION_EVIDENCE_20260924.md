# G1-2 affine single-child selector obstruction — evidence (2026-09-24)

## Kernel-checked atom

`G1_2AffineSingleChildSelectorObstruction20260924.lean` proves
`pairwise_cover_does_not_imply_single_child_selector`.  The theorem combines:

- pairwise disjointness of the two nonempty canonical children;
- exact image reassembly of the anchored cell by their union; and
- failure of every same-child `jointCell` selector.

The focused check

```sh
lake build Research.NoiseSelectedRectification.G1_2AffineSingleChildSelectorObstruction20260924
```

passes.  Its printed axiom closure contains only `propext`,
`Classical.choice`, and `Quot.sound`.

## Disposition

This is a finite interface countermodel, not an affine-sheet counterexample.
Together with `G1_2AffineSingleChildSelectorCriterion20260924`, it fixes the
earliest missing affine producer: prove actual whole-image containment in one
literal canonical allocated child, or refine the anchored allocation along
the existing canonical child boundaries and keep the resulting cross index.

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`; the ledger, executable backlog, and phase
matrix retain G1-2 as `in_progress`.
