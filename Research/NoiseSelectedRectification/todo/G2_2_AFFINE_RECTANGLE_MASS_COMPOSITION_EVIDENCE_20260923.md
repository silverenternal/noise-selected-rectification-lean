# G2-2 affine rectangle mass composition (2026-09-23)

## Checked atom

`G2_2AffineCoupledRectangleMass20260923.lean` composes all three parts of
`affine_coupled_rectangle_certificate` through the generic Tonelli rectangle
domination theorem.  It proves

```text
∫⁻ (a,t) in [-R,R] × [-S,S],
  exp(-((a+t)^2+t^2)) d(a,t) ≤ ofReal (4 R S)
```

for `0 ≤ R` and `0 ≤ S`, with the integrand represented as the literal
`ENNReal` density `affineCoupledDensity` and measure `volume.prod volume`.
The intermediate theorem retains the factorized bound
`ofReal (2R) * ofReal (2S)`.

The proof uses, and only uses, the certificate's three components:

1. pointwise coupled-density product envelope;
2. normal-window integral bound;
3. exact tangent interval integral.

It discharges envelope measurability and uses
`P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope`
on the literal rectangle.

## Focused replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineCoupledRectangleMass20260923.lean
```

Passed.  The printed axiom reports for both exported theorems contain only
`propext`, `Classical.choice`, and `Quot.sound`.

## Interface diagnosis

This is a real finite coordinate-model composition, but it cannot currently
be applied to the finite-linear NSR-S COV module without new identification
lemmas.  The latter transports an arbitrary finite-dimensional source through
a frozen linear equivalence and produces
`frozenHaarPulledProductDensity e rho`; the rectangle result concerns concrete
`ℝ × ℝ`, `volume.prod volume`, and `affineCoupledDensity`.  No existing theorem
identifies those densities, instantiates an NSR-S skeleton by the affine
sheet, or realizes a canonical owned cell as this full rectangle with its
base-charge premise.  Therefore this atom proves neither a physical NSR-S
cell bound nor a G2-2 tail or BL conclusion.

The module is registered and included in
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_r7_branches.json`: 9,684 build jobs,
13,466 trusted declarations, 531 cited / 1,034 local / 0 missing / 0
uncovered; SHA-256
`6d14fae49781f6013fbe902b8fe577df65b85e789ae23a34423c8f4e0a8b65a8`.
