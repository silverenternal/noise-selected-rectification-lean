# R4 normalized conditional partition evidence — 2026-09-21

## Registered atom

`R4BranchAdaptedNormalizedConditionalPartitionAtom20260921.lean` registers
`normalized_weightedNearestGaussianEnvelope_conditional_partition_add`.

For a fixed normalized weighted-nearest-Gaussian density, a measurable event
`s` and its relative complement inside a measurable positive-mass conditioning
window `t` satisfy

\[
 P(s\mid t)+P(t\setminus s\mid t)=1.
\]

The Lean proof constructs the disjoint identity
`(s ∩ t) ∪ (t \ s) = t`, applies set-integral additivity, and divides only by
the explicitly positive mass of `t`. This is the local good/bad branch-mass
accounting needed by the coalescing comparison.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedNormalizedConditionalPartitionAtom20260921.lean
```

The printed axiom boundary contains `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorryAx`.

## Scope and disposition

This is a fixed-scale conditional probability identity. It does not construct
an NSR-S allocation or branch partition, prove a moving-scale limit, identify
a posterior, or establish a publication-priority conclusion. R4 remains
`priority_unverified`.
