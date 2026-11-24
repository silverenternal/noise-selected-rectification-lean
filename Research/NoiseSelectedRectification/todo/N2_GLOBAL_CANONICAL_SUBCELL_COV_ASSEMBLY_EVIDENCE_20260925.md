# N2 global canonical subcell COV assembly (2026-09-25)

`N2GlobalCanonicalSubcellCOVAssembly20260925.lean` closes the exact
cellwise physical COV consumer for the one global countable canonical
allocation.  For every allocated disjointified cell it proves:

1. the cell is a measurable subcell of its own reciprocal-grid canonical
   source;
2. the corresponding nonlinear chart image is measurable;
3. the image integral equals the source-cell integral weighted by the literal
   absolute derivative determinant.

The result is genuinely global over the single Lindelöf/disjointified
allocation and uses one source and one chart per index.  It preserves the
physical objects exactly and does not confuse the ambient Lebesgue COV with a
Hausdorff zero-slice/coarea formula.

## Remaining scope

This closes only the same-allocation local COV layer.  It does not prove the
normal-coordinate likelihood transport, a finite common Gaussian/`G_q`
budget, or a small-noise posterior limit.  Those remain separate N2/N3
premises.

## Replay

The module is registered and checked with:

```text
lake env lean Research/NoiseSelectedRectification/N2GlobalCanonicalSubcellCOVAssembly20260925.lean
lake build FlowAArchitectureProofs
bash scripts/check_nsr_trusted_boundary.sh
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused replay and full build passed.  The full build completed 10,137
jobs; the trusted-boundary replay checked 18,238 declarations and admitted
only `propext`, `Classical.choice`, and `Quot.sound`.  Coverage was 608 cited
sources, 1,487 import-closure sources, 0 missing, and 0 uncovered in
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260925_second_stage_n2_global_canonical_subcell.json`
(SHA-256
`c7cabe9ff2e7680d0994f8dbca3574b8c3b4481333072a260a1584dc15f755f9`).
