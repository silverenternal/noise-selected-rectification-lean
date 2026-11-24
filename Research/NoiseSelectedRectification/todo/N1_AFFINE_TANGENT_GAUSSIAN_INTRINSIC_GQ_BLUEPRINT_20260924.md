# N1 affine tangent Gaussian to intrinsic G_q blueprint (2026-09-24)

## Literal weight

Use the already defined integrable tangent weight

```text
affineTangentGaussianEnvelope t = ENNReal.ofReal (exp (-t^2)).
```

The wider `exp (-t^2/4)` separable tangent envelope is not needed for this
comparison.  The intrinsic principal Gaussian on the horizontal sheet is
`exp (-t^2/2)`, so `exp (-t^2)` has the direct globally valid ordering.

## Pointwise proof

At `z = affineSheetHorizontalParam t`:

1. `exp (-t^2) <= exp (-t^2/2)` by `t^2 >= 0`;
2. the right side is the literal skeleton `gaussianWeight z`;
3. `normalGram z = 1`, so it is the Gaussian-over-Gram principal term;
4. the existing closed-grid theorem proves the full `G_q` bracket is at least
   its principal term;
5. monotonicity of `ENNReal.ofReal` yields the requested typed inequality.

## Indexed consumers

Export the same pointwise bound on:

- every literal pair-owned tangent base;
- every pair-disjointified tangent base;
- every natural encoded joint-image tangent base;
- every natural ordered-disjoint owner used by the physical reassembly.

Also integrate the pointwise inequality over each encoded owner.  The right
side remains the literal horizontal pullback of the intrinsic `G_q` density;
no constant floor coefficient or canonical charge is substituted.
