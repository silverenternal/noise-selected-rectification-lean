# R4 branch-adapted left-halfline majorant blueprint

Date: 2026-09-24

## Scope

This atom supplies the first pointwise large-separation ingredient for the
left halfline of display (13). It neither changes variables in a Lebesgue
integral nor states a restricted-integral estimate.

For `0 < L` and `y ≤ L / 2`, define

```text
h_L(y) = exp(-(y^(2m) (y-L)^(2n))/2),
d_L(y) = min(|y|, |y-L|).
```

The registered conclusions are

```text
d_L(y) = |y|,
L / 2 ≤ |y-L|,
(L/2)^(2n) ≤ (y-L)^(2n),
h_L(y) ≤ exp(-(y^(2m) (L/2)^(2n))/2).
```

The final inequality is the exact pointwise majorant used before the intended
scaling `u = L^(n/m)y`. Its exponent retains both the remote contact order
`n` and the exact half-separation factor.

## Boundary

The manuscript range `L ≥ 2` entails `0 < L`, so the declarations apply to
that range. They do not establish a transform's measurability, Jacobian,
halfline image, integral equality/inequality, lower mass, or display (13).
