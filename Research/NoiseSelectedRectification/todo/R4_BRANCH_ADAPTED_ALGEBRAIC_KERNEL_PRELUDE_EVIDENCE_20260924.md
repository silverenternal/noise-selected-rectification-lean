# R4 algebraic-kernel prelude: evidence (2026-09-24)

`R4BranchAdaptedAlgebraicKernelPrelude20260924.lean` registers the literal
two-contact algebraic kernel and proves `h_nonneg`, `h_reflect`, and
`scaled_nearestContact_distance`.

Focused verification:

```sh
lake build Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924
```

The module prints only `propext`, `Classical.choice`, and `Quot.sound`; it
contains no `sorry`, custom axiom, or `opaque` declaration.  The atom stops
before integrability and therefore supplies no normalization, moment,
probability, total-variation, priority, or submission conclusion.  The
next producer is recorded in
`R4_BRANCH_ADAPTED_DISPLAY13_LEAN_AUDIT_20260924.md`.
