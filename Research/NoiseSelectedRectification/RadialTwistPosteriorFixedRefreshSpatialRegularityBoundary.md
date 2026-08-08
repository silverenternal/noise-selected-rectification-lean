# Fixed-refresh spatial-regularity boundary

## Certified local result

`RadialTwistPosteriorFixedRefreshLocalLipschitz.lean` proves, for the actual
full posterior quotient `posteriorVelocity κ c t` at `0 < c ≤ 1` and
`0 ≤ t < 1`:

1. an explicit Lipschitz certificate on `Metric.ball z 1` around every
   observation `z`;
2. `LocallyLipschitz (posteriorVelocity κ c t)`;
3. a.e. Fréchet differentiability on each such ball, both for restricted
   planar Lebesgue measure and for the repository's restricted
   `standardGaussianMeasure`.
4. a Borel `fderiv` selection, a radius-dependent local Gaussian `L∞` and
   `L²` derivative certificate on every closed ball, and global
   volume/Gaussian-a.e. differentiability by countable-ball exhaustion
   (`RadialTwistPosteriorFixedRefreshDerivativeLocality.lean`).
5. a Borel coordinate-divergence selection with local Gaussian `L∞`/`L²`
   certificates. `RadialTwistPosteriorFixedRefreshDerivativeTail.lean` also
   proves the exact global reduction: a future global Gaussian `L²` bound for
   this `fderiv`, together with the already proved velocity `L²`, yields
   `div v-z·v ∈ L¹(gamma)` for the same quotient.

The proof uses the genuine quotient throughout. Its two inputs are
`exists_floor_actual_posteriorVelocity_bounds` (a compact-cylinder lower
denominator floor plus numerator/denominator spatial moduli) and Mathlib's
finite-dimensional Rademacher theorem
`LipschitzOnWith.ae_differentiableWithinAt_of_mem`. The Gaussian statement
uses the already-certified
`standardGaussianMeasure_absolutelyContinuous_volume`.

This is not an assertion that a new differentiable model field has been
introduced: all derivatives concern the same fixed-refresh quotient used in
M1--M3 and in the `L²` statements.

## Exact remaining M5 boundary

The local a.e. derivative does **not** yet produce the global derivative and
divergence package required by Ambrosio--Figalli, Theorem 1.2. In particular,
the project still lacks proofs of all of the following for the *same* field on
`[0,T] × gamma`:

- a global Gaussian-integrable matrix representative of
  `D_z posteriorVelocity` (the Borel `fderiv` selection is now available,
  but only with radius-dependent local estimates);
- `L¹_t L^q(gamma)` control of its symmetric part, for a displayed `q > 1`;
- the Gaussian weak-divergence identity
  `div_gamma b = div b - z · b` and `L¹_t L^q(gamma)` control of that term;
- exponential integrability of `[div_gamma b]_-` at the theorem's required
  exponent.

The fixed-refresh `L²` field estimate is already available through
`posteriorVelocity_memLp_two_timeGaussian`; it does not control the derivative
tail. A valid next proof must differentiate both source integrands under the
Gaussian integral, retain the complete denominator in the quotient rule, and
derive a *global* Gaussian majorant. Local compact constants are inadequate:
their denominator floor is radius dependent, so they cannot be silently
integrated over all observations.

Accordingly the defensible M5 statement is now: **the actual fixed-refresh
posterior quotient has a Borel derivative selection, local Gaussian
`L∞`/`L²` derivative certificates, and Gaussian-a.e. differentiability, but
the global Gaussian Sobolev/divergence/compression hypotheses for an RLF have
not been proved.**
