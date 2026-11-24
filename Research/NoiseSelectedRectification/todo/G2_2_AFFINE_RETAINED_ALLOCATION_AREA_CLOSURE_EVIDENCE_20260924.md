# G2-2 retained allocation area closure evidence (2026-09-24)

Source: `G2_2AffineRetainedAllocationAreaClosure20260924.lean`.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineRetainedAllocationAreaClosure20260924.lean
```

The replay passed.  `#print axioms` for
`AffineCommonWindowRetainedAllocation.exists_labelZero_areaCertificate`
reports only `propext`, `Classical.choice`, and `Quot.sound`.  The theorem
contains no `sorry`, custom axiom, or substituted map/measure/index.
