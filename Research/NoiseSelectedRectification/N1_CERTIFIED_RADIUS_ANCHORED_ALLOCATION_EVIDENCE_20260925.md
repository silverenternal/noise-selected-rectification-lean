# Certified-radius anchored allocation (2026-09-25)

## Result

The allocation-radius obstruction is closed in
`N1CertifiedRadiusAnchoredAllocation20260925.lean` without changing the
existing allocation structure or its callers.

The local theorem

```text
exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_radius
```

accepts any positive caller-supplied tangent radius.  It shrinks the ambient
ball so that every literal zero-fibre point in that ball belongs to the image
of `actualZeroSlice` on the specified closed tangent ball.  The proof uses the
actual rank-selected product chart, local target-fibre recognition, and the
existing local inverse agreement.

The new compatible structure

```text
CertifiedRadiusAnchoredSliceAllocation
```

contains an existing `ZeroFibreAnchoredSliceAllocation` together with:

- a positive radius for each selected centre;
- containment of its tangent cell in that exact closed ball; and
- the exact local normal-Gram Hausdorff area identity on the returned cell.

The constructor

```text
exists_certifiedRadiusAnchoredSliceAllocation
```

chooses the all-measurable-subcells certificate first.  It then constructs
ambient balls whose zero-fibre restrictions lie in those certified slice
images, applies the existing ownership-refined Lindelof disjointification,
and defines every tangent cell as

```text
certified closed ball ∩ actualZeroSlice ⁻¹' refined zero-fibre cell.
```

Continuity on the certified ball makes this pullback Borel.  The image equals
the refined zero-fibre cell in both directions, and containment in the
certified ball is immediate from the definition.

## Unconditional refined-subcell assembly

Under the same fibre-wide common normal-rank hypothesis already used by the
existing refined assembly, the theorem

```text
exists_certifiedRadiusAnchoredSliceAllocation_area_assembly_of_common_normalRank
```

constructs a compatible allocation and proves

```text
euclideanHausdorffMeasure n data.zeroFibre
  = sum over i of the normal-Gram integral on A.anchored.tangentCell i.
```

There is no residual tangent-cell containment premise.  The allocation
provides Borelness, pairwise disjointness, zero-fibre coverage, exact slice
image realization, compatible radii, and every local area identity.

The common-rank hypothesis remains necessary to express the countable sum
using one ambient Hausdorff dimension.  Rank-varying fibres remain handled
piecewise by the existing normal-rank partition modules.

## Kernel check

The dependency and focused target were compiled with:

```sh
lake env lean -o \
  .lake/build/lib/lean/Research/NoiseSelectedRectification/N1GeneralFixedSliceRefinedSubcellArea20260925.olean \
  Research/NoiseSelectedRectification/N1GeneralFixedSliceRefinedSubcellArea20260925.lean

lake env lean \
  Research/NoiseSelectedRectification/N1CertifiedRadiusAnchoredAllocation20260925.lean
```

All three printed declarations report:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` or custom axiom.  No registry or ledger file was
modified.
