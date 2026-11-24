# Promoted near-level cellwise COV assembly (2026-09-26)

## Lean artifact

`Research.NoiseSelectedRectification.N2NearLevelCanonicalSubcellCOVAssembly20260926`

This file instantiates the existing canonical Borel-subcell COV theorem on
the actual promoted cells
`nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n`.
The two exported declarations are:

* `measurableSet_nearLevelCanonicalAllocatedCell_chart_image`;
* `integralOn_nearLevelCanonicalAllocatedCell_chart_image_eq_integralOn_actualDerivative`.

For each allocation index, the canonical source index, literal stratum base,
and reciprocal-grid COV certificate are the ones already selected by the
promoted allocation.  The proof uses the existing subset certificate
`nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex`; it does not
replace the allocation by a new cover.  Thus the chart image is measurable
and its ambient square change-of-variables identity is exact on the actual
disjointified cell.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2NearLevelCanonicalSubcellCOVAssembly20260926.lean
```

passes.  Both printed axiom lists contain only `propext`, `Classical.choice`,
and `Quot.sound`; no `sorryAx` occurs.

## Scope boundary

The result is an ambient square COV identity with the literal determinant.
It does not identify the chart image with a Hausdorff zero-fibre image, prove
normal-coordinate transport, or furnish the common `G_q` majorant.  Therefore
the remaining N2/N3 transport and budget obligations stay explicit.
