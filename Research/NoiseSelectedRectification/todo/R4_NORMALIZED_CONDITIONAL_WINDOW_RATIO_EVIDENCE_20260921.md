# R4 normalized conditional window ratio (2026-09-21)

`R4BranchAdaptedNormalizedConditionalRatioAtom20260919.lean` is registered in
`lakefile.lean` and in the transitive trusted boundary.  Under positive
fixed scale, positive contact lower floor, the explicit contact floor/cap
hypotheses, and positive unnormalized mass of a measurable conditioning
window `t`, it proves exactly

```text
∫_{s ∩ t} normalized envelope / ∫_t normalized envelope
  = ∫_{s ∩ t} envelope / ∫_t envelope.
```

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedNormalizedConditionalRatioAtom20260919.lean
```

Its public theorem's axiom report contains only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

The result is fixed-scale conditional probability bookkeeping.  It does not
establish a moving-scale contact asymptotic, a posterior/TV theorem, or a
general NSR-S conclusion.  R4 remains `priority_unverified`.
