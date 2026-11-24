# G1-2 ambient refined allocation with actual-slice evidence (2026-09-21)

## Checked module

`G1_2AmbientRefinedAllocationActualSlice20260921.lean` composes the owned
ambient common-window germ with the Lindelöf and least-index allocation API.
The focused command is:

```sh
lake env lean Research/NoiseSelectedRectification/G1_2AmbientRefinedAllocationActualSlice20260921.lean
```

The two printed declarations have only `propext`, `Classical.choice`, and
`Quot.sound` in their axiom closure.

## What is now proved

For every literal zero-fibre point, `fibre_eq_iUnion` chooses one literal
stratum containing that point.  The new common-window theorem then chooses
that owned centre's positive ambient ball.  It proves the ball is open,
contains the centre, lies in the selected rank chart source, and has
zero-fibre restriction contained in the fixed-centre `actualZeroSlice` image
on the recorded closed coordinate ball.

The global theorem applies the existing refined source/window countable
allocation to this internally constructed family.  It returns countably many
open parent sets and Borel pairwise-disjoint least-index cells covering the
literal zero fibre.  For each selected centre it records a literal owner
stratum, positive radius data, whole-cell containment in that centre's chart
source, and

```text
(disjointifyCover U n ∩ data.zeroFibre)
  ⊆ actualZeroSlice data hclean (centers n) '' closed-coordinate-ball.
```

## Boundary retained

The allocation is ambient.  Its cells can contain off-fibre points, whereas
an `actualZeroSlice` image is fibre-valued.  Therefore this module proves the
forward inclusion only after intersection with `data.zeroFibre`; it proves no
whole-cell image inclusion or equality.  It also does not supply a Borel
tangent pullback, reverse slice-image inclusion, normal-Gram area formula,
or a bridge to the existing near-level rectangle allocation.  Thus G1-2 and
G2-1 remain `in_progress`.
