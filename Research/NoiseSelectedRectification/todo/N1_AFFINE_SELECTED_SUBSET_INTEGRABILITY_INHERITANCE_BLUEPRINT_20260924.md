# N1 selected-subset integrability inheritance blueprint (2026-09-24)

## Literal subcell

Use the independently constructed set

```text
B_S = affineAlignedPhysicalSubset P S
    = P.cell ∩ affineAlignedPhysicalToSelectedProduct P ⁻¹' S.
```

Its registered subset theorem gives `B_S ⊆ P.cell`.

## Physical premise

Apply `IntegrableOn.mono_set` directly to the unchanged real physical
Gaussian-likelihood integrand and ambient `volume`:

```text
IntegrableOn physicalWeight P.cell volume
  -> IntegrableOn physicalWeight B_S volume.
```

## Coordinate-derivative premise

Let `chart`, `Xi` and `e` be the exact objects in
`lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct`. Image and
preimage monotonicity give

```text
e ⁻¹' (chart '' B_S) ⊆ e ⁻¹' (chart '' P.cell).
```

Apply `IntegrableOn.mono_set` to the unchanged live derivative-coordinate
integrand on these two domains.

## Consumer boundary

This closes both integrability obligations for instantiating the frozen-Haar
COV theorem on `B_S`. It does not itself discharge Borel measurability of all
coordinate/product cells, the common inverse window, or the final product-set
identity. Those premises must be supplied by their literal set middleware.
