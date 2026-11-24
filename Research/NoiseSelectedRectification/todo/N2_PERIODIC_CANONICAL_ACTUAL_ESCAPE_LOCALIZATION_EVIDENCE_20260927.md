# Literal periodic canonical-source escape localization

`N2PeriodicCanonicalActualEscapeLocalization20260927.lean` examines the exact
`HasLowResidualCoreSourceTransport` gate for the original least-grid
`canonicalPhysicalRegion`. It does not replace that region with an abstract
selected-source family.

The theorem `actual_source_transport_failure_escapes_every_horizontal_slab`
proves the following conditional statement. If the gate fails, then for every
real horizontal bound `R` and every `ε > 0`, there are an integer shift `k`
and a physical point `x` such that

- `R < |(planeToPair x).1|`;
- `‖periodicNSRSSkeleton.residual x‖ < ε`;
- `periodicPlaneTwoShift k x` lies in `periodicFundamentalCompactCore` and in
  the literal `canonicalPhysicalRegion`; and
- `x` lies outside that literal region.

The companion theorem
`actual_source_transport_failure_escapes_every_closed_ball` gives the same
conclusion with `R < ‖x‖`. The horizontal theorem is sharper: the established
small-residual vertical-band estimate confines the vertical coordinate, so
failure must escape along the noncompact sheet direction.

The proof uses the existing equivalence between canonical nonescape and the
restricted transport gate, the compact-core translate supplied for every
small-residual escape, and a residual gap on each compact horizontal slab.
It therefore rules out any bounded sequence of literal-source transport
counterexamples with residual tending to zero.

This is failure localization, not a counterexample or a proof of the gate.
The complete reciprocal-grid COV certificate still includes the selected
strict-IFT source at each translated centre. Existing pointwise source
neighborhoods do not give the uniform selected-source control needed to
establish transport across the full periodic orbit. Canonical near-level
nonescape remains unresolved.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalActualEscapeLocalization20260927.lean
```

The command succeeds. Both theorem axiom reports list only `propext`,
`Classical.choice`, and `Quot.sound`; neither theorem uses `sorry`.
