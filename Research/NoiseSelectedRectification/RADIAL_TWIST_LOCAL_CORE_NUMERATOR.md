# Radial-Twist Local Core Numerator

`RadialTwistLocalCoreNumerator.lean` closes the local numerator half of the
terminal OU boundary-layer calculation. It follows the project’s
counterexample-first workflow: constants and dimensions are checked before a
limit is stated, and the uncontrolled branch is retained explicitly.

For an interior core root `x₀`, the source box has width `ε = 1-t` and
standard-Gaussian mass `O(ε²)`. On that box:

- the raw target displacement is `O(ε)`;
- the velocity-normalized displacement is uniformly bounded;
- the planar posterior kernel is at most `O(ε⁻²)`.

The formal theorem therefore proves a scale-cancelled bound for the actual
Bochner integral over the local box. Dividing this local contribution by the
actual core denominator is also finite, using the independently proved local
denominator lower bound.

This is not yet a bound for the complete core branch velocity. The file
defines the exact remainder

```text
core numerator − local-box numerator
```

and proves that the full core velocity is the local contribution plus this
remainder divided by the core denominator. The remaining minimal analytic
gate is the nonlocal annulus estimate

```text
‖nonlocal remainder‖ ≤ M · core denominator.
```

This estimate must come from genuine Gaussian annulus concentration, branch
separation, or symmetry cancellation. It cannot be inferred from the local
mass calculation alone. No statement in this module claims the full velocity
limit, rectification, or polar selection.
