# R4 moving algebraic-kernel positive-mass blueprint

Date: 2026-09-24

## Scope

For the literal kernel

```text
h m n l y = exp (-(y^(2m) (y-l)^(2n)) / 2),
```

and positive natural contact orders, turn the existing finite-mass producer
`integrable_h` into the strict normalizer inequality
`0 < integral h m n l`.  This is the finite-positive-normalizer atom only.

## Checked construction

Use the explicit compact witness `Icc (0 : Real) 1`.  For every `y` in this
interval, the literal exponential satisfies `h m n l y > 0`.  Its Lebesgue
volume is `ofReal (1 - 0) = 1`, hence is strictly positive.  Therefore the
interval lies in `Function.support (h m n l)` and measure monotonicity gives
strictly positive volume of that support.  Apply
`integral_pos_iff_support_of_nonneg_ae` with:

1. global nonnegativity from `h_nonneg`;
2. global integrability from `integrable_h hm hn l`;
3. the positive support measure just obtained from the compact witness.

## Deliberate boundary

The compact witness is used only to certify strict positivity of the literal
whole-line integral.  The proof performs no reflection change of variables,
does not bound the integral uniformly in `l`, and does not prove either
midpoint/contact-moment estimate or display (13).
