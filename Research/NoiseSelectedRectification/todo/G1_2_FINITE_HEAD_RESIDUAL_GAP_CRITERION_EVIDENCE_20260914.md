# G1-2 Exact Finite-Head Residual-Gap Criterion

Date: 2026-09-14

Status: **passed as a conditional set-theoretic atom only.** This does not
establish a residual gap for an NSR-S source head, a finite rectangle cover,
or an almost-everywhere replacement.

## Checked Lean Results

`P2NSRSFiniteHeadResidualGapCriterion.lean` proves, for arbitrary sets `H`
and `R` in the NSR-S ambient space,

```text
H inter {z | norm (residual z) < delta} subset R
  iff
forall z, z in H \\ R -> delta <= norm (residual z).
```

The open inequality in `residualNearLevelSet` is essential: the omitted-set
bound is non-strict. Its companion theorem records the boundary change for a
closed sublevel set:

```text
H inter {z | norm (residual z) <= delta} subset R
  iff
forall z, z in H \\ R -> delta < norm (residual z).
```

Thus the missing condition named `G_H,R` in
`G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md` is exactly
the hypothesis needed for the proposed open-near-level exhaustion. The atom
does not infer that condition from compact cores, local IFT rectangles,
Borelness, nonescape, or `G_q`.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteHeadResidualGapCriterion.lean
lake build Research.NoiseSelectedRectification.P2NSRSFiniteHeadResidualGapCriterion
lake env lean scripts/NSRTrustedBoundary.lean
```

All commands exited zero on 2026-09-14. The module build completed with 2963
jobs. The registered trusted-boundary audit checked 11176 VPSP declarations.
Both theorem axiom reports contain only:

```text
propext, Classical.choice, Quot.sound
```

Source SHA-256:

```text
7cf0ff9c23b12daad57ecb88276b9e6bb30831a5532dcf88e1b534c2215afc18
```

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.
