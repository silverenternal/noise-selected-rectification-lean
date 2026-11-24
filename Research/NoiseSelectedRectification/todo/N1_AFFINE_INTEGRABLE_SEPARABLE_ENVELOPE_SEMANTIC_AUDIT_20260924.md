# N1 affine integrable separable envelope semantic audit (2026-09-24)

## Verdict

`passed_scoped`.

The integration owner completed the focused serial Lean replay.

## Algebra audit

The selected rate is the literal positive number `1/4`.  The coercivity claim

```text
(1/4) a^2 + (1/4) t^2 <= (a+t)^2 + t^2
```

is certified by the sum of squares

```text
12 * (right - left) = (3*a + 4*t)^2 + 5*t^2.
```

Thus both coordinate decay terms are forced by the actual coupled quadratic;
neither is inserted as an unrelated majorant.

## Literal density audit

The left-hand density remains the registered
`affineCoupledDensity a t`.  The right-hand factors are both the same literal
function

```text
ENNReal.ofReal (exp (-(1/4) * x^2)).
```

The product comparison uses monotonicity of `exp` and exact multiplication of
the two real exponentials before applying `ENNReal.ofReal`.

## Integrability audit

Both one-dimensional factors use Mathlib's
`integrable_exp_neg_mul_sq` with the checked coefficient `1/4 > 0`.
`hasFiniteIntegral_iff_ofReal` converts this to the required ENNReal
`lintegral < infinity` statements.

The product-cylinder theorem uses the existing Tonelli/product-envelope
middleware.  Restricted envelope integrals are bounded by their full-axis
integrals.  Consequently:

- arbitrary measurable normal/tangent product cylinders have finite mass;
- the whole product plane has finite mass;
- every tangent-base-only disjointified coordinate owner has finite mass;
- exact COV transports the result to every corresponding physical owner.

## Relation to earlier envelopes

The earlier `affineBaseWeight = 1` remains useful for a finite tangent base
and explicit area charge.  It cannot establish integrability on the whole
tangent axis.  This module supplies the missing decaying tangent envelope and
does not rewrite or overstate the earlier theorem.

No canonical physical region, canonical child, `sliceCharge`, selected
inverse-COV density, or posterior claim occurs here.
