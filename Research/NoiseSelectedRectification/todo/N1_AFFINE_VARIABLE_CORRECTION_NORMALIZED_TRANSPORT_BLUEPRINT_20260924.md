# N1 variable-correction normalized transport blueprint (2026-09-24)

## Scope

This is a second-stage N1/G2 atom.  It starts from the proved nonconstant
correction and keeps the actual aligned cell, selected rank coordinate,
product cell, reference measures, and densities literally fixed.

## Measures

For one `AffineAlignedFirstNormalTubeCell P`, prior, and `epsilon`, define:

1. the corrected explicit physical measure on `Plane` as
   `(volume.restrict P.cell).withDensity
     (correction * explicitWeight)`;
2. the live selected measure on the exact dependent normal-by-tangent product
   as `(productVolume.restrict (affineAlignedSelectedProductCell P))`
   with density `affineAlignedLiveSelectedProductWeight P prior epsilon`;
3. the physical-to-selected map as the literal
   `rankSelectedOrthogonalProductChart` at
   `P.R.A.allocation.anchored.center 0`;
4. normalization of a measure `mu` as `(mu univ)⁻¹ • mu`.

The existing pointwise factorization proves that the corrected explicit
physical measure is exactly the aligned physical numerator measure.

## Earliest missing typed premise

The required law-level bridge is

`Measure.map physicalToSelected correctedExplicitMeasure = liveSelectedMeasure`.

Under this premise and measurability of the same literal map, pushforward
commutes with normalization and the total masses agree automatically.

The registered aligned inverse-COV theorem currently gives only equality of
the two measures' values on `univ`, expressed as equality of two whole-cell
integrals.  It does not give the displayed measure equality on every
measurable selected subset.

## Counterexample atom

Two distinct Dirac measures on `Real`, at zero and one, both have total mass
one.  This proves that equality of whole-cell mass alone cannot justify the
missing pushforward equality or equality of normalized laws.

## Claim boundary

The module will prove an exact conditional normalized transport and an exact
generic obstruction.  It will not assert that the current inverse-COV
hypotheses already establish the missing measure-level premise, nor call an
unnormalized or zero/infinite-mass measure a probability law.
