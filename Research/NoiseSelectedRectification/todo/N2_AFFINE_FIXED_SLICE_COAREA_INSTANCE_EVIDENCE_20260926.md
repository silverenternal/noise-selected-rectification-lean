# N2 affine fixed-slice/coarea instance evidence (2026-09-26)

`N2AffineFixedSliceCoareaInstance20260926.lean` closes an affine-scoped
fixed-slice area atom without an `ExternalInjectiveAreaCertificate` caller
field.  For every compact source slice `K : Set ℝ`, the literal affine
horizontal parametrization is an isometry, and the file proves

```text
volume K = μHE[1] (affineSheetHorizontalParam '' K).
```

The same file proves a repeated-owner fibre budget for compact pairwise
disjoint source slices.  If each affine image is contained in its labelled
owner region, then the tsum of source volumes over every repeated owner fibre
is bounded by that owner's H¹ measure.  The proof uses only the explicit
isometry, compact-image measurability, source disjointness transported through
injectivity, and the existing disjoint-owner measure budget.  It does not use
or hide an external injective area formula.

This is a positive affine instance only.  It does not assert compactness of
the current noncompact encoded tangent bases, does not prove generic nonlinear
coarea, and does not supply the missing generic disjointified allocation image
identification.

Verification:

```text
lake env lean Research/NoiseSelectedRectification/N2AffineFixedSliceCoareaInstance20260926.lean
```

Result: success; `#print axioms` reports no `sorryAx`.
