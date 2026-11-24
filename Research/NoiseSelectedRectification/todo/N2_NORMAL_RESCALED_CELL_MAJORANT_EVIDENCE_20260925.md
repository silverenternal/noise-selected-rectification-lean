# N2 normal-rescaled cell-integral majorant (2026-09-25)

The module `P2NSRSNormalRescaledCellMajorant20260925.lean` closes the
normal-coordinate compact-head majorant atom.  For a literal stratum base
`x`, certified Taylor window, and fixed closed normal ball, it proves

```text
∃ ε₀ > 0, ∀ 0 < ε < ε₀,
  ∫_head rescaledNormalLikelihood(ε)
    ≤ ∫_head exp(-((σ/2)*‖u‖)^2/2).
```

The threshold is uniform on the whole head.  The envelope's ENNReal
lintegral on every compact head is finite.  The proof consumes the existing
normal-scale pointwise bound and compact continuous integrability, then uses
`integral_mono_ae`; it introduces no axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalRescaledCellMajorant20260925.lean
```

This is a normal-coordinate cell-integral middleware result.  It does not
instantiate `P2NSRSPhysicalMajorant.Spec`: physical inverse-chart transport,
cell decomposition, and countable-cell uniformity remain explicit N2/N3
obligations.
