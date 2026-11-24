# N2 disjoint-owner fibre measure budget (2026-09-26)

## Verified artifact

`N2DisjointOwnerFiberMeasureBudget20260926.lean` proves
`tsum_measure_fiber_le_owner_region`.

Given measurable pairwise-disjoint cells `cell n`, an arbitrary repeated owner
label `label n`, and containment
`cell n ⊆ ownerRegion (label n)`, the theorem proves for every owner `a`

```text
∑' b : (label ⁻¹' {a}), μ (cell b) ≤ μ (ownerRegion a).
```

The proof uses `tsum_meas_le_meas_iUnion_of_disjoint` followed by monotonicity;
no injectivity, finite-fibre, or cardinality hypothesis is used. Thus physical
disjointness is used only for additivity, never misread as label injectivity.

## Scope and N2 consequence

This is the strongest currently available geometry-conditioned replacement for
the missing global label-injectivity/fibre-card producer. It can be consumed
with a density-weighted measure when the physical Gq slice mass is represented
as a measure of the cell. The current NSR API still exposes Gq masses as
restricted `lintegral`s and does not yet provide the corresponding common
weighted measure plus owner-region identification. Therefore
`N2_UNIFORM_FIBRE_CARD` and `N2_GLOBAL_LABEL_INJECTIVITY` remain blocked; this
artifact is a conditional middleware, not their closure.

## Validation

- `lake env lean Research/NoiseSelectedRectification/N2DisjointOwnerFiberMeasureBudget20260926.lean`
  passes.
- The declaration reports only the standard trusted axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
