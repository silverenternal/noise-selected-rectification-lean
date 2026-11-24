# R4 branch-adapted right-halfline majorant blueprint

Date: 2026-09-24

## Scope

This atom transports the existing left-midpoint pointwise majorant to the
right midpoint halfline for the literal display-(13) kernel. It proves no
substitution or statement about a restricted integral.

For `0 < L` and `L / 2 ≤ y`, the contact-swapping midpoint reflection is

```text
h m n L y = h n m L (L - y).
```

The left-halfline theorem applies because `L - y ≤ L / 2`, with its order
parameters instantiated as `(n, m)`. Since the even power of `L - y` equals
that of `y - L`, the registered result is

```text
h m n L y ≤ exp(-((y - L)^(2n) * (L/2)^(2m)) / 2).
```

Thus the right-root displacement has contact order `n`, and the frozen left
contact has order `m`; neither order nor the sign of the right displacement
is silently changed.

## Boundary

The manuscript's large-separation range `L ≥ 2` implies the stated `0 < L`
hypothesis. This atom does not prove a halfline image under a map, a Jacobian,
measurability, an integral inequality, lower normalizer mass, display (13),
or display (14).
