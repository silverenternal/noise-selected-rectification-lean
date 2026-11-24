# N1 affine uniform normal constant semantic audit (2026-09-24)

## Verdict

`passed_scoped`.

The typed implementation passed its focused serial Lean replay after the
shared build lane became available.

## Literal-object audit

| Role | Literal object | Audit result |
|---|---|---|
| explicit chart | existing measure-preserving `affineSheetGlobalProductCoordinateInv` COV | no selected strict-IFT chart is substituted |
| determinant envelope | constant `1` used by the exact measure-preserving explicit COV | not asserted to equal a selected-local-inverse determinant |
| normal window | `Icc (-R) R` | identical for every index |
| tangent cell | `disjointifyCover base n` | only the base is disjointified |
| coordinate cell | `Icc (-R) R ×ˢ disjointifyCover base n` through the existing `fibrewiseDisjointifiedCoordinateCell` | retains the whole normal fibre |
| coordinate density | existing `affineCoupledDensity` | no live inverse-COV density substitution |
| normal constant | `ENNReal.ofReal (2 * R)` | independent of `n`, finite for every real `R` |
| local charge | `coefficient n * euclideanHausdorffMeasure 1 (sameCrossImage n)` | exact named cross-image; no canonical-child enlargement |

## Composition audit

The common constant comes from the existing square-completion envelope and
its literal `Icc` integral.  Product domination is then applied separately to
each cell, with the same normal window.  The final multiplication uses only
the supplied same-index tangent-base area inequality.

The physical handoff assumes an exact COV equality between a caller's physical
mass and this coordinate integral.  It does not infer that equality from
Borelness, source containment, or a density envelope.

## Exact remaining geometric producer

For a concrete global family one must still construct `base : Nat -> Set
real` and prove

```text
volume (disjointifyCover base n)
  <= coefficient n * euclideanHausdorffMeasure 1 (sameCrossImage n).
```

For a physical mass theorem one must additionally prove the exact same-cell
COV equality requested by
`physicalMass_le_uniformConstant_mul_sameCrossImage_of_explicitCOV`.

These are deliberate typed premises.  Replacing either with an old canonical
`sliceCharge` would lose one-time cross-image accounting and is not licensed.

## Scope boundary

This atom proves a uniform constant for the explicit affine coupled seed.  It
does not identify that seed with the live selected inverse-COV density, does
not close old canonical nonescape, and does not prove a physical allocation
cover.
