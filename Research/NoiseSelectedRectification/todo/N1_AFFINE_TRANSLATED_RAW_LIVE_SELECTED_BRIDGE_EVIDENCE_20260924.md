# N1 affine translated-raw/live-selected bridge evidence (2026-09-24)

## Artifacts

- `N1AffineTranslatedRawLiveSelectedBridge20260924.lean`
- `todo/N1_AFFINE_TRANSLATED_RAW_LIVE_SELECTED_BRIDGE_BLUEPRINT_20260924.md`
- `todo/N1_AFFINE_TRANSLATED_RAW_LIVE_SELECTED_BRIDGE_SEMANTIC_AUDIT_20260924.md`

## Implemented atoms

1. Exact selected product cell alias.
2. Exact live selected frozen-Haar product-weight alias.
3. Pointwise raw-versus-prior-likelihood equality characterization.
4. Same-cell integral equivalence identifying the only missing bridge.
5. Pointwise-to-integral bridge and its composition with selected inverse-COV.

## Static checks

- The anchored centre is identical on every explicit-weight occurrence.
- Both physical integrals use `P.cell` and ambient `volume`.
- The selected integral uses the canonical product cell and product volume.
- The selected inverse determinant and Haar factor remain inside the live density.
- No normalized posterior claim is made.
- No `sorry` or `admit` occurs in the Lean source.
- No registry, ledger, backlog, or phase-matrix file was changed.

## Replay status

`passed_scoped`.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineTranslatedRawLiveSelectedBridge20260924.lean
```

Result: exit code `0`.

All three printed declarations depend only on:

```text
propext
Classical.choice
Quot.sound
```

The initial replay exposed unresolved names for `residualGaussianLikelihood`
and `SourceNormal`.  The source now imports and opens their actual defining
modules, `P2NSRSCanonicalComplementSuppression` and
`P2NSRSSourceLocalNormalSectionEstimate`.  A redundant `rfl` after a closing
`rw` was also removed.  No `sorryAx` remains.

The module is now registered.  `lake build FlowAArchitectureProofs` completed
9,987 jobs; the trusted-boundary source scan passed, and the transitive audit
checked 16,239 VPSP declarations with only the standard three foundations.
