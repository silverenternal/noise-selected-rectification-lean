# Evidence: affine canonical first-child neighbourhood

Lean artifact:

- `Research/NoiseSelectedRectification/G2_2AffineCanonicalFirstChildNeighborhood20260924.lean`

Main checked declarations:

- `affineCanonicalFirstBase_mem_source`
- `affineCanonicalChild_zero_eq_source_inter_zeroFibre`
- `affineCanonicalChild_zero_mem_nhdsWithin_firstBase`
- `exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre_center_zero`
- `exists_affineCommonWindowRetainedAllocation_center_zero`
- `exists_affineCommonWindowRetainedAllocation_firstCanonicalChild_local`
- `exists_aligned_labelZero_firstCanonicalChild_areaCertificate`

Focused replay:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineCanonicalFirstChildNeighborhood20260924.lean
```

Result: passed.

The printed trusted boundary for every promoted declaration is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` appears.

