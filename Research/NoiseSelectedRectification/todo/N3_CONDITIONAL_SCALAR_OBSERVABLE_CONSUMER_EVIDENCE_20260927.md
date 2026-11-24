# N3 conditional scalar observable consumer evidence (2026-09-27)

## Claim

For a countable discrete root-label state space, an explicit `ℓ¹` convergence
of conditional label weights implies convergence of every bounded scalar
observable, provided the signed observable series and absolute label-error
series are supplied as summability interfaces. No literal physical caller is
claimed here; such an instantiation needs additional profile-specific
summability interfaces.

## Formalization

`N3ConditionalScalarObservableConsumer20260927.lean` proves
`bounded_scalar_observable_of_l1`. Given `p ε i`, limiting weights `q i`, a
bound `‖φ i‖ ≤ C`, `0 ≤ C`, explicit absolute-error and signed-series
summability, and an explicit summability premise for the limiting observable
series, the theorem proves convergence of the observable sum.

## Scope boundary

This is a discrete root-label scalar consumer. It does not imply ambient
physical total variation, Wasserstein convergence, physical coarea/Hausdorff
transport, canonical source transport, or N6 composition. Summability is an
explicit premise; it is not inferred from pointwise boundedness, in accordance
with `N3DiscreteCompletionSummabilityObstruction20260927.lean`.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N3ConditionalScalarObservableConsumer20260927.lean` passed.
- Full `lake build` and trusted-boundary audit are run by the parent integration.
- The module contains no `sorry` or custom axiom; its printed trusted axioms are
  restricted to `propext`, `Classical.choice`, and `Quot.sound`.
