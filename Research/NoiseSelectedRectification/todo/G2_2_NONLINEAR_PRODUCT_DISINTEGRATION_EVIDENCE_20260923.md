# G2-2 nonlinear product-disintegration evidence — 2026-09-23

## Registered artifact

`G2_2NonlinearProductDisintegrationInterface20260923.lean` is registered in
both `FlowAArchitectureProofs` source lists in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.

## Checked commands

```sh
lake env lean Research/NoiseSelectedRectification/G2_2NonlinearProductDisintegrationInterface20260923.lean
lake build Research.NoiseSelectedRectification.G2_2NonlinearProductDisintegrationInterface20260923
```

Both passed. The targeted Lake build completed 2,990 jobs. Its two printed
axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
A focused `sorry`/`sorryAx` scan found no matches, and `git diff --check`
passed.

## Exact theorem boundary

The theorem starts from a measurable transport `T`, measurable density `J`,
and the supplied global identity

```lean
Measure.map T (μ.withDensity J) = κ
```

as well as the supplied exact subcell relation

```lean
sourceCell = T ⁻¹' productCell.
```

It derives the restricted weighted pushforward and the corresponding
weighted `ENNReal` integral formula. No raw-volume product transport,
product disintegration, or allocation-cell preimage equality is derived.
