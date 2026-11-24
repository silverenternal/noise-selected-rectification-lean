# Periodic sheet physical tangent-occupancy tail

`N2PeriodicSheetRescaledTangentTail20260927.lean` consumes the existing
integrable normal × tangent Gaussian majorant for the genuine nonlinear
periodic sheet kernel. Dominated convergence proves that its mass outside
the physical tangent core `|s|<N` tends to zero. The module then derives
one `N` for each `η>0` that bounds the **actual rescaled sheet density**
tail by `η` for every positive noise level.

It also proves the exact restricted COV from the original physical region

```text
periodicSheetTube ∩ {x | N ≤ |x.1|}
```

to the rescaled tangent tail, preserving the half-strip indicator and the
Jacobian `epsilon`. The final theorem states

```text
∀ η>0, ∃ N, ∀ epsilon>0,
  integral(physical sheet tangent tail, posterior density) / epsilon < η.
```

This is a genuine physical-coordinate finite-noise tail for a nonlinear
noncompact sheet, with actual tangent occupancy retained. It is **not** a
tail theorem for the original canonical selected allocation: no theorem
yet shows its later cells lie outside a finite physical tangent core or
identifies the selected complement with this tube tail. The isolated
rank-two branch and cemetery estimates are separate existing modules.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2PeriodicSheetRescaledTangentTail20260927.lean
```

All four printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.
