# Full Radial-Twist Pushforward Decomposition

## Exact decomposition

`RadialTwistFullPushforwardDecomposition.lean` upgrades the restricted core
formula to an exact decomposition of the full Gaussian pushforward:

```text
(Fₜ)♯γ₂ = μcore + μoutside,

μcore = (Lebesgue | Fₜ(C)).withDensity qcore,
μoutside = (Fₜ)♯(γ₂ | Cᶜ).
```

The proof splits the source measure on the measurable set `C`, uses
linearity of `Measure.map`, and substitutes the previously proved RN formula
only for the core summand. It also proves that the outside term retains
exactly the Gaussian mass of `Cᶜ`. Nothing asserts that the two target-side
summands have disjoint support.

## Posterior-denominator consequence

For every nonnegative measurable quantity represented by an `ENNReal`
integrand, the full integral dominates its core integral. More generally, for
an arbitrary nonnegative kernel `K`,

```text
∫ K(x,y) d((Fₜ)♯γ₂)(y)
  = ∫ K(x,y) dμcore(y) + ∫ K(x,y) dμoutside(y)
  ≥ ∫ K(x,y) dμcore(y).
```

Thus a strictly positive core Mehler/OU-kernel denominator implies strict
positivity of the corresponding full denominator at the same point and
parameters.

## Remaining boundary

The kernel theorem is abstract and pointwise. It does not supply:

- a concrete Mehler kernel or its normalization;
- a uniform lower bound as a noise or time endpoint is approached;
- quantitative suppression of the outside-core overlap;
- numerator derivative estimates or a posterior quotient bound.

Those require a separate convolution analysis. In particular, positivity at
each fixed parameter must not be promoted to endpoint-uniform positivity.
