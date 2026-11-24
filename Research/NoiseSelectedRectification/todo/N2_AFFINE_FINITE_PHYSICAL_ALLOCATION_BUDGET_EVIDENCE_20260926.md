# N2 affine finite physical allocation budget evidence (2026-09-26)

`N2AffineFinitePhysicalAllocationBudget20260926.lean` proves
`finset_sum_volume_affinePhysicalImage_le_fullCylinder`. For every explicit
affine chart, normal radius, allocation, nonescape witness, and nonempty zero
fibre, every finite head of image-cell ambient volumes is bounded by the volume
of the complete fixed-normal-window cylinder.

The proof discharges image measurability and pairwise disjointness from the
existing affine chart/image identities, rewrites the countable disjoint union
as a measure tsum, applies `ENNReal.sum_le_tsum`, and rewrites the union to the
full cylinder. Therefore this affine positive instance has no caller-supplied
owner-containment or image-injectivity premise. It remains affine-scoped and
ambient-volume only; it does not close generic promoted allocation Hausdorff
transport or epsilon-dependent physical domination.

Verification:

```text
lake env lean Research/NoiseSelectedRectification/N2AffineFinitePhysicalAllocationBudget20260926.lean
```

Result: success; `#print axioms` reports no `sorryAx`.

The same module also proves `finset_sum_weighted_affinePhysicalMass_le_uniform_mul_fullHausdorff`: every finite head of the explicit physical weighted masses is bounded by the affine normal determinant constant times the complete encoded H¹ union. The local affine COV bound and H¹ countable reassembly discharge the owner budget for this fixed affine model.
