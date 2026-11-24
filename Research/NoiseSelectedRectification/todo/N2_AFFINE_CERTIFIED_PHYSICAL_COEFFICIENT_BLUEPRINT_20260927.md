# Affine certified physical coefficient (2026-09-27)

**State:** passed for the physical coefficient definition, exact cell formula,
normalizing factor, and same-allocation conservation. Fixed-cell likelihood
limits remain open for these certified ambient cells.

## Lean-facing atom

For the literal affine skeleton and any existing
`CertifiedRadiusAnchoredSliceAllocation A`, define the physical coefficient
measure on ambient points by pushing the normalized standard Gaussian tangent
measure through the literal horizontal parametrization:

```text
ν := Measure.map affineSheetHorizontalParam (gaussianReal 0 1)
physicalCoefficient A i := ν (A.anchored.ambientCell i ∩ zeroFibre).
```

Prove `∑' i, physicalCoefficient A i = 1` and, after conversion to real,
`HasSum (fun i => (physicalCoefficient A i).toReal) 1`. Show separately that
the normal Gaussian factor is exactly
`gaussianPDFReal 0 1 0 * ∫ u, exp(-u²/2) = 1`; the horizontal map is an
isometry, so its one-dimensional Hausdorff Jacobian is `1`. On each cell the
coefficient is the integral of `gaussianPDFReal 0 1 t` over the preimage of
that exact ambient cell. This is the physical likelihood coefficient, distinct
from the closed-grid `G_q` budget charge.

The implemented names are `affinePhysicalCoefficientMeasure`,
`affineCertifiedPhysicalCoefficient`,
`affine_normalGaussian_coefficient_eq_one`,
`affineCertifiedPhysicalCoefficient_eq_gaussian_integral`,
`tsum_affineCertifiedPhysicalCoefficient_eq_one`, and
`hasSum_affineCertifiedPhysicalCoefficient_toReal_one` in
`N2AffineCertifiedPhysicalCoefficient20260927.lean`.

## Predecessors and proof steps

1. `N1CertifiedRadiusAnchoredAllocation20260925` gives measurable disjoint
   ambient cells covering the exact zero fibre.
2. `N1AffineHorizontalGaussianTransport20260924` gives the actual horizontal
   zero-fibre parametrization and its isometry.
3. `N3AffineActualFullEvidenceLimit20260926` provides the real full-evidence
   coefficient `1` from the normal Gaussian rescaling. Independently verify
   its normalizing-factor identity using the standard Gaussian PDF integral.
4. The pushforward Gaussian measure is supported on the zero fibre and is a
   probability measure. Apply measure reassembly on the same certified cells
   to get exact total coefficient `1`, then use finiteness to obtain real
   `HasSum`.

## Failure gate and analytic boundary

If cell coverage or disjointness is dropped, the coefficient sum need not be
`1`. If the horizontal chart is not the literal zero-fibre parametrization,
the coefficient may refer to the wrong allocation. The measure identity
alone does not establish fixed-cell small-noise `Tendsto` for these certified
ambient cells: their off-fibre sections may move or have nontrivial boundary.
That analytic producer must be proved separately before applying the generic
finite-head mass-conservation theorem to actual certified-cell likelihoods.

## Verification

`lake env lean Research/NoiseSelectedRectification/N2AffineCertifiedPhysicalCoefficient20260927.lean`
passed. All four `#print axioms` outputs contain only `propext`,
`Classical.choice`, and `Quot.sound`.
