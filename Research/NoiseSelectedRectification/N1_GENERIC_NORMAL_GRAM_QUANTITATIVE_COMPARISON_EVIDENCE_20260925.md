# N1/G2 quantitative normal-Gram comparison evidence (2026-09-25)

Scope: second-stage N1/G2 only.

## Kernel-checked modules

- `N1GenericNormalGramQuantitativeComparison20260925.lean`
- `N1GenericFiniteNoiseGramCaller20260925.lean`

Focused checks:

```text
lake env lean Research/NoiseSelectedRectification/N1GenericNormalGramQuantitativeComparison20260925.lean
lake env lean Research/NoiseSelectedRectification/N1GenericFiniteNoiseGramCaller20260925.lean
```

Both completed successfully.  Every printed theorem boundary uses only:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` in either checked boundary.

## Closed determinant middleware

The comparison module proves:

1. `singularValues_ge_of_mul_norm_le`: from
   `c * ‖v‖ ≤ ‖A v‖`, every singular value indexed below the domain
   dimension is at least `c`.
2. `normalGramFactor_ge_pow_of_mul_norm_le`:
   `c ^ finrank U ≤ normalGramFactor A`.
3. The dual upper bound and
   `normalGramFactor_ratio_comparison` on a common domain, allowing distinct
   codomains.
4. `normalGramFactor_restrict_subspace_le_canonical`: an equal-dimensional
   subspace restriction has volume at most the intrinsic canonical-normal
   restriction.  The middleware is the orthogonal projection into
   `(ker B)ᵖ`; its norm is at most one, so its `normDet` is at most one.

## Closed forward/frozen comparison

On the derivative-strengthened closed-grid ball, the module first proves

```text
(half Cramer scale) ^ base normal rank
  ≤ frozen residual canonical normalGramFactor.
```

It then proves the exact inequality required by
`haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real`:

```text
data.normalGram z ≤ D *
  normalGramFactor (canonicalNormalRestriction frozenDerivativeAtZ)
```

with the explicit finite constant

```text
D = ‖canonicalNormalRestriction (Df z)‖ ^ movingNormalRank /
    (gluedPivotDerivativeCramerScale f x / 2) ^ baseNormalRank.
```

The caller module applies this result at the literal `actualZeroSlice` and
discharges the old free Gram-comparison hypothesis of the finite-noise
principal-charge gate, assuming that literal point lies in the strengthened
radius.  The remaining finite-noise work is therefore the relative
off-zero multiplier bound and the geometric proof that the relevant inverse
rectangle stays inside this strengthened radius; the forward/frozen Gram
comparison itself is closed.

