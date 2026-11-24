# R7 named raw-root to internal h/g density composition — evidence

Source: `R7CriticalEscapeRootHGDensityComposition20260924.lean`.

It registers
`criticalEscapeHGDensity_eq_of_scalar_root_escapeScale`, which composes only
`criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale` with
`criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff`.

Focused verification passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalEscapeRootHGDensityComposition20260924.lean
lake build Research.NoiseSelectedRectification.R7CriticalEscapeRootHGDensityComposition20260924
```

`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.
Registered-tree replay evidence will be appended after the full checks finish.

## Registered-tree replay status

The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.
A full trusted-boundary replay was attempted after registration but is currently
**blocked externally**: the independently registered target
`G2_2AffineSelectedSquareCanonicalRNProduct20260924` fails to elaborate due to
missing `IsCanonicalOwnedCOVCell`, `linearProductHaarFactor`, and `SourceNormal`
identifiers. Thus no whole-tree replay pass is claimed here. The focused module
build is valid evidence only for this R7 declaration.
