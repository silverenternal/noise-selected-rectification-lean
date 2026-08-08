# Multibranch Endpoint: Tail Mass Is Not Posterior Mass

Consider an abstract core/outside split with outside source prior `p`, core
likelihood `L_c`, and outside likelihood `L_o`. The outside posterior weight is

```text
w_o = p L_o / ((1-p)L_c + p L_o).
```

The controlling quantity is therefore prior odds times the likelihood ratio,
`[p/(1-p)] [L_o/L_c]`, not `p` alone.

## Minimal Gaussian counterexample

Let `epsilon=1-t`, `p_epsilon=exp(-a/epsilon)`, and use the planar kernel with
variance `c epsilon²`. Put the outside branch on the observation and give the
core branch squared separation `2 c a epsilon`. Lean proves exactly

```text
L_c = p_epsilon L_o,
w_o = 1 / (2-p_epsilon) >= 1/2.
```

Thus the outside source mass is smaller than every power of `epsilon`, yet its
posterior weight does not vanish. This is an abstract two-branch obstruction,
not a claim that the radial-twist branches realize these exact locations.

## Correct sufficient condition

If `L_o/L_c <= R`, Lean proves

```text
w_o <= [p/(1-p)] R.
```

For `p<=1/2`, this becomes `w_o<=2pR`. Hence a valid endpoint proof must bound
the likelihood ratio strongly enough that `pR -> 0` (at the desired rate).
Source-tail super-polynomial decay without a compatible likelihood-ratio bound
is insufficient. If branch velocities can differ, this condition must then be
combined with the exact error identity in `PosteriorMultibranchQuotient.lean`.
