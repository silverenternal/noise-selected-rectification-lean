# N1 affine canonical boundary volume-null evidence (2026-09-26)

**Status:** passed focused affine atom; registration deferred to the root
agent.

Source:
`N1AffineBoundaryRemainderVolumeNull20260926.lean`.

Exports:

- `volume_affineSheet_zeroFibre`;
- `volume_affineCanonicalBoundaryRemainder_zero`.
- `withDensity_affineCanonicalBoundaryRemainder_zero`, for any density with
  respect to ambient volume.
- `withDensity_restrict_affineCanonicalBoundaryRemainder_zero`, for any
  restricted ambient volume and density, without requiring a measurable cell
  in the statement.

Focused replay:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineBoundaryRemainderVolumeNull20260926.lean
```

passed.  The printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or custom axiom occurs.

This closes the ambient-volume boundary-null premise for the a.e. core-cover
adapter and its with-density variants.  The core candidate measurability,
hereditary selected local-COV, and the exact dimensional bridge into
two-dimensional live tube measures remain separate obligations.

The module also proves `withDensity_affineCanonicalBoundaryRemainder_zero`:
any density with respect to ambient volume assigns zero mass to the boundary
remainder. The boundary set's explicit measurability is retained as a caller
argument; this still does not identify the H¹ core measure with a corrected
2D physical tube measure.

The stronger wrapper `withDensity_restrict_affineCanonicalBoundaryRemainder_zero`
handles every restricted ambient-volume source `volume.restrict C` and every
ENNReal density. It supplies the boundary-null handoff needed by corrected
cell source components without requiring measurability of `C`.
