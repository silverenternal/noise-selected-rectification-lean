# N1 common-rank kernel-dimension bridge evidence (2026-09-26)

`N1CommonRankKernelDimensionBridge20260926.lean` proves the finite-dimensional
rank-nullity bridge used by variable-slice assembly.  For linear maps `A` and
`B` with the same finite-dimensional source (codomains may differ), equality
of `Module.finrank` of their ranges implies equality of `Module.finrank` of
their kernels.  Its contrapositive records that unequal fibre dimensions force
unequal range ranks.

This is a typed algebraic middleware result.  It does not assert equality of
kernel subspaces, injectivity, physical image transport, Hausdorff measure
transport, or existence of a common-rank chart family.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N1CommonRankKernelDimensionBridge20260926.lean
```

Exit code: 0.  The declarations use only the trusted base axioms
`propext`, `Classical.choice`, and `Quot.sound`.
