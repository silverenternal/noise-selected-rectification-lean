# Multibranch Posterior Quotient Gate

Suppose a conditional numerator and denominator split into core and outside
branches:

```text
N = N_core + N_out,
D = D_core + D_out,
v_core = N_core / D_core,
v_out = N_out / D_out.
```

For positive denominators, `PosteriorMultibranchQuotient.lean` proves the
exact identity

```text
v_full = w_core v_core + w_out v_out,
w_out = D_out / (D_core + D_out),
v_full - v_core = w_out (v_out - v_core).
```

Thus a small outside source probability is not the required error estimate.
One must control the posterior likelihood ratio `w_out`, prove agreement of
the two branch velocities, or combine both. The formal counterexample chooses
outside prior mass `epsilon`, outside likelihood `1`, and core likelihood
`epsilon²`; then the outside posterior weight stays at least `4/5` for every
`0<epsilon<1`, despite the vanishing outside prior.

For the radial-twist OU bridge, the next valid target is therefore a
branch-complete localized estimate in the `epsilon=1-t` boundary layer. The
Gaussian tail estimate alone cannot close the velocity quotient. This is an
elementary covered fact, used here as a proof-design gate rather than a novelty
claim.
