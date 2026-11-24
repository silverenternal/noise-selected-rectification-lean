# R4 normalized conditional branch-composition evidence — 2026-09-21

## Registered atom

`R4BranchAdaptedNormalizedConditionalCompositionAtom20260921.lean` registers
`normalized_weightedNearestGaussianEnvelope_conditional_union_compose`.

For a fixed positive Gaussian precision, fixed two-contact geometry, and the
explicit positive contact floor and finite contact cap, let `t` and `u` be
disjoint measurable branches with strictly positive normalized masses. For
any measurable event `s`, it proves the exact identity

\[
 P(s\mid t\cup u)=P(s\mid t)P(t\mid t\cup u)
                  +P(s\mid u)P(u\mid t\cup u),
\]

where each probability is the literal normalized weighted-nearest-Gaussian
set integral. The proof splits numerator and denominator by disjoint
set-integral additivity, then clears only the explicitly positive branch and
union denominators.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedNormalizedConditionalCompositionAtom20260921.lean
```

The printed axiom boundary is only `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorryAx`.

## Scope and disposition

This is a fixed-scale, two-branch conditional-probability composition law. It
does not establish moving-scale asymptotics, construct an NSR-S branch
partition, or identify an NSR-S posterior. R4 remains `priority_unverified`.
