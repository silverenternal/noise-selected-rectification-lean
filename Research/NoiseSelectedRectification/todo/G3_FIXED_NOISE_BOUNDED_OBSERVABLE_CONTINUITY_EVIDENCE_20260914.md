# G3 fixed-noise bounded-observable continuity evidence

`P3FixedNoiseBoundedObservableContinuity.lean` proves two checked statements:

- `continuous_normalized_observable`: the normalized expectation written as
  an evidence quotient is continuous in time for any bounded strongly
  measurable real observable;
- `continuous_integral_energyProbabilityLaw`: the equivalent statement for
  the integral against the actual `energyProbabilityLaw`.

Both statements derive their denominator from the actual positive evidence.
The numerator is controlled by the observable bound and the likelihood bound
`exp (-E / (2 epsilon^2)) <= 1`; no supplied evidence floor, law continuity,
or observable limit is used.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P3FixedNoiseBoundedObservableContinuity.lean \
  -o /tmp/P3FixedNoiseBoundedObservableContinuity.olean
```

The focused check exits successfully. Both printed axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

This is a finite, fixed-noise continuity atom. It does not establish a
noise-uniform evidence floor, compact-time zero-noise convergence, a selected
posterior curve, or a limiting PDE. G3 remains blocked on those requirements.
