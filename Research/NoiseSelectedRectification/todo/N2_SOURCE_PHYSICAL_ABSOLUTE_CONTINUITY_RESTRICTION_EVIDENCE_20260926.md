# N2 cellwise source/physical absolute continuity restriction — evidence (2026-09-26)

`N2SourcePhysicalAbsoluteContinuityRestriction20260926.lean` closes the
cellwise logical adapter for the source/physical nullity gate.  If the
physical measure `ν` is absolutely continuous with respect to the source
measure `μ`, then for every allocation cell `C`,
`ν.restrict C ≪ μ.restrict C`; hence every source-null subset of `C` is also
physical-null after restriction.  It also proves the exact converse
characterization: `ν ≪ μ` iff this restricted certificate is available for
every cell, with the whole-space cell supplying the reverse implication.

This is a local null-set middleware only.  It supplies no chart identity,
Hausdorff/coarea transport, epsilon-dependent domination, or claim that the
current NSR physical allocation satisfies the global absolute-continuity
premise.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SourcePhysicalAbsoluteContinuityRestriction20260926.lean
```

passes; the three declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

The same module includes the explicit empty-cell Dirac countermodel:
`ν.restrict ∅ ≪ μ.restrict ∅` holds vacuously for `μ = 0`, `ν = δ₀`, while
`ν ≪ μ` fails. Thus a proper-cell certificate family cannot be promoted to a
global gate unless it includes a whole-space (or equivalent covering) condition.
