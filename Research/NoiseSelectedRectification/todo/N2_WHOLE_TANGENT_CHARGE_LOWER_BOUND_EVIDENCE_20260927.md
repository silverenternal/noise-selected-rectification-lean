# Whole-tangent cell charge: uniform-Haar obstruction

`N2WholeTangentChargeLowerBound20260927.lean` audits the explicit coefficient
introduced by the full-space tangent Gaussian envelope. On every actual
selected cell it proves

```text
selectedCellExplicitSublevelCharge(n)
  ≥ exp(1/2) · linearProductHaarFactor(L_n) · prior.normalizingConstant.
```

The proof is quantitative: the selected determinant floor is
`1/(gridIndex+1)`, so its reciprocal is at least one; the translated-centre
exponential is at least one; and both full-space normal and tangent
Gaussian integrals are at least one in every finite dimension, including
dimension zero. It then proves that if `linearProductHaarFactor(L_n) ≥ h > 0`
uniformly in the selected index, the ENNReal sum of **these exact explicit
coefficients** is `∞`. Conversely, finiteness of that sum precludes any
positive uniform Haar floor.

Focused replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2WholeTangentChargeLowerBound20260927.lean
```

All five printed declarations pass with only `propext`, `Classical.choice`,
and `Quot.sound`. The uniform-Haar hypothesis has **not** been proved for
the literal affine canonical selector; this file does not claim the affine
instance. It shows why summing the full-tangent per-cell coefficients is
structurally unsuitable in any nondegenerate common-frame class. A sharper
charge must preserve actual tangent occupancy or use a common physical
product frame. Generic N2 remains open.

Later closure: `N2WholeTangentGramObstruction20260927.lean` proves the
complete affine product derivative Gram equals one at every base point and
instantiates divergence of these exact crude coefficients for the actual
affine selected family under explicit `hnonescape`. The initial theorem
above remains conditional; the affine uncertainty at the time of its
registration is superseded. The genuine affine common-frame tail is
unaffected.
