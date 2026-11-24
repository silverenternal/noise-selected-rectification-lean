# G1-2 allocated restriction: pointwise-witness bridge (2026-09-18)

## Kernel-checked result

`G1_2AllocatedRestrictionPointwiseBridge.lean` proves
`allocated_zero_restriction_eq_actual_image_pullback_of_pointwise_witness`.
For an allocated rectangle piece `A` and the literal fibre `Z`, the proof
derives `MeasurableSet (A ∩ Z)` from the allocation measurability theorem and
`zeroFibre_eq_iUnion` (the latter uses the countable measurable stratum
decomposition).  Given the explicit pointwise certificate

```text
∀ y ∈ A ∩ Z, ∃ t ∈ coordinate ⁻¹' C, actual t = y,
```

the theorem obtains the exact identity

```text
A ∩ Z = actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' (A ∩ Z)).
```

The declaration has no `sorryAx`; checked with:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedRestrictionPointwiseBridge.lean
```

## Exact remaining blocker

The current NSR-S allocation API supplies `A` and proves `A ∩ Z` is a
measurable zero-fibre restriction, but it does not supply the displayed
pointwise tangent witness for one fixed source/window `(C, coordinate,
actual)`.  The fixed-source common-window theorem supplies local inverse
agreement only on `C`; it does not show that every point of `A ∩ Z` lies in
that image.  Consequently this atom cannot be specialized to an unconditional
allocation-to-image theorem without a new common-window coverage or image
realization lemma.  G1-2 remains `in_progress`.
