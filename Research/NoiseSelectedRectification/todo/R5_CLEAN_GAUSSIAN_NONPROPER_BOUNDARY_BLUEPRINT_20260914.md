# R5 clean Gaussian nonproper boundary: blueprint

## Scope

Package the existing P1 escaping posterior as one theorem-level sharpness
interface.  The model is the scalar smooth map

`F(x) = exp(-x^2/2) sin(pi x)`

with the actual normalized standard Gaussian prior and Gaussian likelihood.
This is a Gaussian-prior model in the ordinary Bayesian sense.  This atom does
not claim that the scalar model has been instantiated as an NSR-S skeleton;
that bridge is not present and is not assumed here.

## Atomic claims

1. The declared prior density is positive everywhere and integrable.
2. `F` is smooth and every integer is an exact regular zero.
3. The physical zero-dimensional Gaussian branch coefficient is not
   summable.
4. The true normalized posterior measures along the declared positive noise
   schedule are not tight.

The final conjunction proves only a logical boundary: local clean geometry and
a Gaussian prior do not force either the global budget or posterior tightness.
It does not assert a full NSR-S counterexample, an ambient residual limit, or
any historical novelty claim.

## Dependencies and checks

Use the previously certified actual-posterior proof, not a formal Laplace
series: `P1EscapingPosteriorMeasureTightness.lean`.  Use
`P1EscapingTubeComplexity.lean` for the factorwise budget obstruction.
Run focused Lean compilation and inspect `#print axioms` for the four exposed
theorems.
