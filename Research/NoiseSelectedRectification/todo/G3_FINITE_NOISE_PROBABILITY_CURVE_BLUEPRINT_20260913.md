# Fixed-noise probability curve blueprint

## Statement

For a probability prior `μ` on a Borel topological space and an energy
`E : ℝ → X → ℝ`, assume each spatial section is measurable, the energy is
nonnegative, and `t ↦ E t x` is continuous for each `x`. For each fixed
positive noise `ε`, construct the actual probability law with density

`exp (-E t x / (2 * ε^2)) / integral (exp (-E t · / (2 * ε^2)))`

relative to `μ`, and prove continuity of this probability-valued time curve
in the weak topology. This must derive normalization and continuity from
energy assumptions, not take a law or its observable limits as input.

## Proof dependencies

1. Reuse `P3FiniteNoiseEnergyDomination` for likelihood domination by one,
   integrability, and strictly positive evidence.
2. Prove mass one for the normalized `withDensity` measure and identify
   integrals of test functions with normalized weighted prior integrals.
3. For each bounded continuous test, dominate the numerator by the test's
   constant supremum norm, and the denominator by one. Apply dominated
   continuity and division by the already positive evidence.
4. Use Mathlib's bounded-continuous-test characterization of the weak
   topology to obtain `Continuous` for the actual probability curve.
5. Instantiate the energy with `‖F t x - y t‖^2` for finite-dimensional
   Euclidean output. Spatial measurability of `F` and pointwise time
   continuity of `F` and `y` supply every energy hypothesis; nonnegativity
   follows from the square. This gives an actual residual-likelihood curve.

## Boundaries and verification

There is no differentiation assumption, no supplied limiting posterior, and
no compact-time small-noise estimate. Without finite evidence or nonzero
evidence, normalized probability construction is invalid; here these follow
from the stated finite nonzero prior and nonnegative finite real energy.
Fixed-noise continuity alone does not pass G3: noise-uniform estimates, the
selected limit curve, its weak PDE and uniqueness remain separate.

Before promoting this subnode, build the new module from the repository root,
audit its transitive axioms, and register its source in the trusted import
graph and execution ledger.
