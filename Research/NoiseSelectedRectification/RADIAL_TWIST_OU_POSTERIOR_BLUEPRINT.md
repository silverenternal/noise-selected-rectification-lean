# Radial-Twist OU Posterior: Exact Next Gate

Status: exact normalization, denominator measure decomposition, and endpoint
boundary scaling fixed; localized analytic quotient still open.

Let `X,W ~ gamma_2` be independent, `T=T_kappa`,
`r_c=sqrt(1-c)`, and

```text
U_c = r_c X + sqrt(c) W,
Z_t^c = (1-t) U_c + t T(X).
```

The conditional Gaussian is centred at

```text
G_(c,t)(x) = (1-t) r_c x + t T(x)
```

with Lebesgue variance `sigma²=(1-t)² c`.  It is not centred at the
zero-noise straight interpolation `F_t(x)=(1-t)x+tT(x)` when `c>0`.
`RadialTwistOUContractedMap.lean` certifies the exact difference

```text
G_(c,t)(x)-F_t(x) = (1-t)(sqrt(1-c)-1)x
```

and the observation decomposition
`Z_t^c=G_(c,t)(X)+(1-t)sqrt(c)W`.

For `c>0` and `t<1`, write `K_(c,t)(z,x)` for the normalized planar
Lebesgue Gaussian kernel with this variance.  The exact posterior formulas are

```text
D_(c,t)(z) = integral K_(c,t)(z,x) d gamma_2(x),
N_(c,t)(z) = integral ((T(x)-z)/(1-t)) K_(c,t)(z,x) d gamma_2(x),
v_(c,t)(z) = N_(c,t)(z) / D_(c,t)(z).
```

The numerator identity follows from
`U_c=(z-tT(x))/(1-t)` after conditioning on `(X=x,Z_t^c=z)`.

## Atomic proof order

1. **Complete.** Define the normalized Lebesgue Mehler kernel separately from any density
   relative to `gamma_2`; prove measurability, finiteness, positivity, and
   bounded-set lower bounds.
2. **Complete at the geometry level.** `RadialTwistOUContractedInjectivity.lean`
   proves the real derivative and sharp core lower-Lipschitz factor for
   `G_(c,t)`, including the `c=1,t=0` collapse. Existing `F_t` theorems are
   not reused as if the maps were equal.
3. **Complete at fixed-parameter denominator level.** Decompose
   `(G_(c,t))_# gamma_2` into core and outside-core measures, then
   convolve both with the positive kernel.  The outside contribution is never
   discarded. `RadialTwistPositiveNoisePosterior.lean` now certifies this
   measure-level decomposition, pointwise positivity, and fixed-parameter
   finiteness.
4. **Complete as an obstruction/scaling atom.** Use the certified scale
   `x=x_0+(1-t)xi`, not a fixed bounded-product
   kernel infimum. `OUPosteriorBoundaryLayer.lean` proves that every fixed
   off-diagonal value is super-polynomially small and that the local
   two-dimensional mass scale `(1-t)^2` exactly cancels kernel height.
5. Prove a branch-complete localized denominator mass bound and an order
   `1-t` cancellation in the posterior-weighted numerator. Common kernel
   height cancels from `N/D`, but the response retains `(1-t)^{-1}`. A source
   tail estimate is insufficient by itself: the certified abstract
   counterexample in `MultibranchLikelihoodAmplification.lean` shows that a
   reciprocal Gaussian likelihood ratio can preserve order-one outside
   posterior weight. The required gate is `prior * likelihoodRatio -> 0`.
   `PosteriorMultibranchQuotient.lean` proves that the core-only velocity error
   is exactly outside posterior weight times branch-velocity mismatch and
   gives a likelihood-amplification counterexample: small source-tail mass by
   itself cannot replace this estimate. `RadialPosteriorBranchGate.lean` now
   tests the gate on the actual radial geometry: at the midpoint caustic, the
   explicit outside branch has Gaussian likelihood ratio
   `exp(-c(4+pi/kappa)/(2(1+sqrt(1-c))^2))` relative to the core branch, hence
   the ratio tends to one as `c→0+`. This closes the pointwise radial
   obstruction, but not a positive-mass caustic Laplace theorem.
6. Balance core, outside-core, and `t -> 1` errors before differentiating the
   endpoint ODE. `TWO_SCALE_POSTERIOR_OBSTRUCTIONS.md` keeps the interior
   small-noise caustic/multibranch regime separate from the terminal
   approximate-identity boundary layer; neither estimate substitutes for the
   other.

At terminal time, `RadialPosteriorBranchGate.lean` proves the contracted
centre has a unique source root and distinct fixed branches have positive
target separation. The remaining terminal obligation is uniform: localize at
the unique root on the `1-t` scale and control the whole outside continuum by
separation plus Gaussian tightness. Pointwise bijectivity alone is not that
integral estimate.

The local core half of that terminal estimate is now closed:
`TranslatedDilatedGaussianMass.lean` supplies an honest `(1-t)^2` Gaussian
mass sandwich, `RadialTwistCoreInteriorMargin.lean` keeps the box inside the
core, and `RadialTwistLocalCorePosterior.lean` proves exact cancellation of
kernel height against that local mass. `PosteriorSeparationGate.lean` reduces
the complement to a uniform separation-plus-tightness obligation.

This order follows the project’s blueprint-first, counterexample-first proof
discipline: the positive-noise map is fixed before formal infrastructure is
scaled, and every later theorem must state whether it concerns `F_t` or
`G_(c,t)`.  No current result proves the full quotient, endpoint-uniform
regularity, the required localized numerator cancellation, the rectification
generator, or polar selection.
