# Generic finite-noise normal multiplier gate

Date: 2026-09-25

## Checked result

`N1GenericFiniteNoiseNormalMultiplierGate20260925.lean` isolates the earliest
off-zero factor in the generic actual inverse chart and proves the strongest
finite-noise bound currently supported by the existing geometry.

The definition `HasActualRelativeNormalMultiplierBound` asks, on one literal
product cell, for

```text
norm(actualRawMultiplier(a,t))
  <= C * actualRawMultiplier(baseNormal,t).
```

This is a relative same-tangent comparison.  It is strictly stronger and
more useful than the absolute compact supremum `B` used internally by the
existing local DCT, because its right side is the zero-slice multiplier that
can later be charged through normal cancellation and the actual weighted
area formula.

The theorem
`norm_actual_rescaledIntegrand_le_zeroSliceMultiplier_mul_gaussian` proves,
for every positive noise level and every rescaled normal/tangent point,

```text
norm(actual finite-noise rescaled COV integrand)
  <= C * actualRawMultiplier(baseNormal,t) * exp(-norm(u)^2/2).
```

The bound holds globally in the rescaled normal variable because the
integrand's indicator restricts the physical point to the same product cell.
Outside that preimage both sides are handled by nonnegativity.

The theorem
`haarFactor_mul_zeroSliceMultiplier_le_principalCharge_real` supplies the
exact pointwise composition with the registered zero-slice charge.  Given

```text
forward normal Gram(z) <= D * frozen-residual normal Gram(z),
```

it proves

```text
Haar * zeroSliceMultiplier(t)
  <= D * prior.normalizingConstant
       * tangentJacobian(t) * gaussianWeight(z) / forwardNormalGram(z).
```

The final factor is precisely the real-valued density represented by
`actualZeroSlicePrincipalChargeIntegrand`.  Thus the projected-Gaussian
factor, relative live multiplier, and registered principal charge now have
a typed factorwise route with no auxiliary envelope.

## Existing factors used

No second Gaussian envelope is introduced.  The proof uses:

1. literal target membership of the chart base;
2. the actual inverse target/germ hypotheses on the same product cell;
3. `residualGaussianLikelihood_le_projectedGaussian`, which gives
   `exp(-norm(u)^2/2)` exactly after normal rescaling; and
4. nonnegativity of the genuine determinant/prior multiplier.

Thus neither a Taylor remainder constant nor a new normal integrability
assumption is needed for the kernel factor.  The existing projected
coordinate is already the sharper finite-noise input on this cell.

## Earliest missing comparison

No existing closed-grid theorem derives
`HasActualRelativeNormalMultiplierBound` with a constant charged to the
displayed powers in `closedGridDerivedIntrinsicGqIntegrand`.

The first unavailable implication is a derivative modulus on the promoted
closed-grid radius.  In schematic form it would have to turn

```text
norm(F(z) - F(x) - DF(x)(z-x)) <= K * norm(z-x)^2
```

together with the base Cramer lower bound

```text
sigma * norm(v) <= norm(DF(x)v)
```

into a bound such as

```text
norm(DF(z) - DF(x)) <= c * sigma
```

for zero-slice points inside `closedGridDerivedUsableRadius`.  The
registered fields do not support this implication: a pointwise quadratic
bound on function values cannot be differentiated to bound the derivative
at an off-anchor point.  A `C²` function can retain that value bound while
its derivative has a narrow, large oscillation away from the anchor.

The closed-grid Taylor certificate controls values of the residual relative
to its derivative at a zero-slice point.  The Cramer scale controls the
zero-point derivative on its intrinsic normal space.  Neither currently
controls, at off-zero inverse coordinates,

```text
abs(det D(Xi composed with base equivalence))
  * gaussianWeight(Xi(a,t))
```

relative to its value at `(baseNormal,t)`.  The qualitative owned inverse
cell supplies continuity and hence an absolute compact bound, but it does
not relate that bound to the closed-grid radius/remainder/Cramer fields at
the zero-slice point.  Consequently replacing the relative comparison by
the existing compact supremum would create the forbidden second cell
envelope.

After this relative multiplier gate, the typed bridge shows that a
projected-Gaussian route needs exactly the displayed comparison of the
zero-slice forward normal Gram with the frozen-residual Gram.  The existing
qualitative frozen-Gram windows have not been connected to this actual
zero-slice cell with a constant derived from the closed-grid fields.  The
limiting route avoids that extra inequality through exact actual normal
Gaussian cancellation.

Concretely, `P2NSRSFrozenGramProjection` obtains its Gram-control radius
from continuity of `fderiv`.  That radius is existential and has no proved
comparison with `closedGridDerivedUsableRadius`.  Proving that the promoted
radius lies inside it would require exactly the missing derivative modulus
above.  The same missing modulus blocks relative control of the
inverse-chart determinant in `actualRawMultiplier`, so both open
comparisons meet the same obstruction first.

The remaining positive theorem must derive both the relative live
multiplier comparison and the displayed Gram comparison, or an integrated
replacement, from the existing closed-grid fields.  Assuming a chartwise
supremum or a summable sequence would not close the intended generic
theorem.

## Verification

```bash
lake env lean Research/NoiseSelectedRectification/N1GenericFiniteNoiseNormalMultiplierGate20260925.lean
```

The focused command passes.  The exported theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
