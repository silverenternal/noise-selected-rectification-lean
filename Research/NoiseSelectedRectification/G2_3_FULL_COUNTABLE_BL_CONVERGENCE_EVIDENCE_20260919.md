# G2-3 full countable exhaustion BL convergence (2026-09-19)

`G2_3CountableDisjointFiniteBLConvergence20260919.lean` proves the fixed-test
observable limit for finite truncations of a countable pairwise-disjoint
measurable exhaustion.  `G2_3CountableDisjointFullBLConvergence20260919.lean`
packages that atom with the complete quantifier over every unit bounded-
Lipschitz test through `SequenceBoundedLipschitzConverges`.

## Checked result

For a finite probability law and a countable pairwise-disjoint measurable
family whose union has full law mass, the finite initial restricted sums
converge against every unit bounded-Lipschitz observable.  The theorem is
pointwise in the test class (the full quantifier is internal to the Prop); it
does not assert a uniform supremum metric over all tests, nor does it identify
the abstract pieces with NSR-S allocation pieces.

## Verification

```text
lake build Research.NoiseSelectedRectification.G2_3CountableDisjointFiniteBLConvergence20260919
lake build Research.NoiseSelectedRectification.G2_3CountableDisjointFullBLConvergence20260919
```

The declarations report only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorryAx` is present.  NSR-S measurability, disjointness, exhaustion, and
source/ownership identification remain upstream obligations, so G2-3 remains
`in_progress`.
