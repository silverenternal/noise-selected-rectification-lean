# OU Posterior Endpoint: Counterexample and Correct Scaling

Write `epsilon=1-t`. The planar posterior kernel has variance
`sigma²=epsilon² c` and radial form

```text
K_epsilon(q) = [2 pi c epsilon²]^-1
                 exp[-q/(2 c epsilon²)],
```

where `q` is squared separation from the deterministic centre.

## What fails

For every fixed `q>0`, `K_epsilon(q)=o(epsilon^N)` for every `N` as
`epsilon→0+`. Consequently, if a fixed bounded source–observation product
contains even one pair separated by `q>0`, no positive pointwise lower bound
for the kernel can hold uniformly through `t→1-`. Fixed-parameter positivity
and the compact lower bounds in `PlanarMehlerKernel.lean` therefore cannot be
promoted to an endpoint-uniform bound.

## Correct boundary layer

At separation `q_epsilon=epsilon² q`, Lean certifies the exact identity

```text
epsilon² K_epsilon(epsilon² q)
  = [2 pi c]^-1 exp[-q/(2c)].
```

The kernel height grows like `epsilon^-2`, while a two-dimensional source
neighbourhood of radius `O(epsilon)` has mass `O(epsilon²)`. These factors,
not a fixed-set kernel infimum, are the correct denominator balance.

For a quotient `N/D`, the common kernel-height scaling cancels. The response
`(T(x)-z)/(1-t)` introduces a separate `epsilon^-1`, however. Closing the
posterior quotient therefore requires a localized numerator cancellation of
order `epsilon`, plus local source-density/Jacobian control and treatment of
all branches. Kernel positivity alone proves none of these.

`OUPosteriorBoundaryLayer.lean` formalizes only the variance identity,
off-diagonal super-polynomial collapse, exact boundary-layer scaling, and the
stable quotient algebra. It does not introduce an analytic posterior axiom or
identify an OU-rectification velocity.

## Multibranch warning

Small outside source mass is not itself a denominator remainder estimate.
`MultibranchLikelihoodAmplification.lean` gives a Gaussian two-branch example
where `p_epsilon=exp(-a/epsilon)` but `L_out/L_core=p_epsilon^-1`, leaving
outside posterior weight at least `1/2`. The correct sufficient gate is a
likelihood-ratio estimate: if `L_out/L_core≤R`, then
`w_out≤[p/(1-p)]R`, so the endpoint proof must establish `pR→0`.
