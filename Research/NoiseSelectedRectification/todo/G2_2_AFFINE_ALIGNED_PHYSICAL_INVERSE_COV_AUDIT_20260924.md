# Affine aligned physical inverse-COV semantic audit (2026-09-24)

## Result audited

`AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar`
proves the exact `hCOV` equality required by the aligned normal-tube
consumer.

## Literal-object check

| Object | Left/producer | Right/consumer | Status |
|---|---|---|---|
| physical cell | `P.cell` | `P.cell` | literal match |
| centre | `P.R.A.allocation.anchored.center 0` | same centre | literal match |
| selected chart | `euclideanRankSelectedProductChart ... centre` | same chart | literal match |
| derivative equivalence | `euclideanRankSelectedProductDerivativeEquiv ... centre` | same equivalence | literal match |
| product cell | `canonicalOwnedCoordinateSubcell ... centre P.cell` | same product cell | literal match |
| physical measure | ambient `volume` | ambient `volume` | literal match |
| product measure | `volume.prod volume` on exact normal/tangent subtypes | same measure | literal match |
| physical density | Gaussian prior times residual likelihood, wrapped by `ENNReal.ofReal` | exact physical weight expected downstream | literal match |
| coordinate density | frozen-Haar pullback of the live selected inverse-Jacobian density | exact `rho` supplied downstream | literal match |

The proof uses `P.window.criterion.square_subset_selectedSource`, not merely
the canonical ball containment.  Product-subcell measurability is derived
from `P.window.criterion.canonical`, `P.cell_measurable`, and
`P.cell_subset_localSource`.

## Excluded substitutions

The theorem contains no `affineSheetGlobalProductCoordinate`,
`affineExplicitRawDensity`, `affineRawFrozenSeed`, explicit-global allocation,
or alternate cell.  It therefore does not identify the generic selected
inverse density with the synthetic raw affine density.

## Remaining premises

The theorem deliberately retains:

* a coordinate window lying in the selected target;
* agreement and `C¹` regularity of the metric local inverse on that window;
* physical and coordinate integrability;
* measurability of the Euclidean coordinate pullback;
* measurability of the live frozen-Haar density.

These are analytic producer obligations.  Selected-source containment alone
does not prove them globally.

## Scope

This closes only physical inverse-COV equality on the aligned `(0,0)` cell.
It proves no cylindrical-domain identity, density envelope, normal integral
bound, posterior tail, general canonical allocation theorem, or novelty
claim.

