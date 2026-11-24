# G1-2 affine explicit-tube replacement evidence (2026-09-24)

## Artifacts

- Blueprint:
  `todo/G1_2_AFFINE_EXPLICIT_TUBE_REPLACEMENT_BLUEPRINT_20260924.md`
- Lean implementation:
  `G1_2AffineExplicitTubeReplacement20260924.lean`
- Semantic audit:
  `todo/G1_2_AFFINE_EXPLICIT_TUBE_REPLACEMENT_SEMANTIC_AUDIT_20260924.md`

## Checked theorem chain

1. `mem_affineExplicitTubeRegion_iff_exists_chart_norm_lt_one`
2. `affine_zeroFibre_subset_explicitTubeRegion`
3. `iUnion_affineExplicitTubeChild_eq_region`
4. `affineExplicitTubeCertificate`
5. `affineExplicitTubeSliceCharge_eq_globalExplicit`
6. `tsum_affineExplicitTubeSliceCharge_lt_top`
7. `residualEvidence_eq_tsum_affineExplicitTubeChild_add_complement`
8. `residualEnergy_ge_explicitTubeGap_of_mem_compl`
9. `setIntegral_residualGaussianLikelihood_explicitTubeComplement_le`

## Replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/G1_2AffineExplicitTubeReplacement20260924.lean
```

Result: passed on 2026-09-24.

Printed trusted boundary for the exported chain:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` is present in the replay output.

## Status

`passed_scoped`.  Registration, aggregate replay, and project-level ledger
updates are intentionally left to the parent serial integration lane.
