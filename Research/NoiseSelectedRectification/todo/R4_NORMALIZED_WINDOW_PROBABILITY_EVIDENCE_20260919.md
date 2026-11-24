# R4 normalized window probability bridge (2026-09-19)

`R4BranchAdaptedNormalizedWindowProbabilityAtom20260919.lean` proves two
fixed-scale interfaces for the literal normalized nearest-contact Gaussian.
For every measurable window `s`, its normalized set integral is exactly the
unnormalized envelope mass divided by the positive whole-line normalizer; the
existing contact-floor/cap estimate then gives the explicit bound

```text
setIntegral(s, normalizedWeightedNearestGaussianEnvelope) ≤ 2 * M / μ.
```

The hypotheses are `σ>0`, `μ>0`, and both selected physical contact values in
`[μ,M]`.  This is a fixed-scale probability bridge only.  It does not identify
the NSR-S law, prove a moving-scale limit, or imply a posterior/TV statement.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedNormalizedWindowProbabilityAtom20260919.lean
```

passes. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.  The module is registered in `lakefile.lean`
and `scripts/NSRTrustedBoundary.lean`. R4 remains `priority_unverified`.
