# N1 canonical-to-replacement selector nesting — evidence (2026-10-07)

## Kernel-checked source

`Research/NoiseSelectedRectification/N1CanonicalReplacementSelectorNesting20261007.lean`

This atom converts a full canonical COV certificate into the explicit quantitative-replacement certificate at the same centre, radius, and Jacobian floor. It drops the canonical certificate's selected-IFT-source inclusion and converts determinant oscillation about the base determinant to oscillation about one using the proved identity derivative at the canonical chart centre.

On a fixed `StratumPivotPiece`, the least replacement certificate index is bounded above by any canonical reciprocal-grid certificate index, in particular the least canonical index. Since a smaller index gives a larger reciprocal radius, the least-canonical source ball and each cell already contained in it lie in the least-replacement source ball. The theorem does not modify the underlying physical cell or identify the replacement source with a `Classical.choose` IFT source.

The exported declarations are:

- `quantitativeReplacementOwnedCOVCell_of_canonicalOwnedCOVCell`
- `fixedPivotReplacementCertificateIndex_spec`
- `fixedPivotReplacementCertificateIndex_le_of_canonicalGridCertificate`
- `canonicalSource_subset_fixedPivotReplacementSource`
- `cell_subset_fixedPivotReplacementSource_of_canonicalSource`

## Focused verification

From the repository root:

```text
lake build Research.NoiseSelectedRectification.N1CanonicalReplacementSelectorNesting20261007
```

The focused Lake build completed successfully (2,977 jobs). The module prints only the permitted foundations `[propext, Classical.choice, Quot.sound]` for each exported theorem; no `sorryAx` or custom axiom is reported.

The transitive audit was run with:

```text
lake env lean scripts/NSRTrustedBoundary.lean
```

It passed and checked 21,527 `VPSP` declarations, including the new bridge. The build replay emitted pre-existing linter warnings in imported modules (`unnecessarySimpa` and deprecated `push_neg`); there were no errors, and the new module itself compiled cleanly.

## Registration and claim boundary

The module is registered in `lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`. This proves only certificate conversion and source nesting on a fixed stratum/pivot piece. It does not prove selector-index equality, replacement/canonical atlas equality, periodic source transport, canonical nonescape, phase-band coverage, or the outstanding generic N2/N3 posterior assembly.
