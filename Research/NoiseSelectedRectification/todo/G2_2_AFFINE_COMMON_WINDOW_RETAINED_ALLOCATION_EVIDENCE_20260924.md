# G2-2 affine common-window retained allocation evidence (2026-09-24)

## Artifacts

- Lean: `G2_2AffineCommonWindowRetainedAllocation20260924.lean`
- Blueprint: `todo/G2_2_AFFINE_COMMON_WINDOW_RETAINED_ALLOCATION_BLUEPRINT_20260924.md`
- Semantic audit: `todo/G2_2_AFFINE_COMMON_WINDOW_RETAINED_ALLOCATION_AUDIT_20260924.md`

## Kernel replay

Run from the repository root:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineCommonWindowRetainedAllocation20260924.lean
```

Observed result: exit code `0`.

The file prints axioms for the retained fixed-source producer, retained ambient
producer, and `exists_affineCommonWindowRetainedAllocation`.  Each reports only:

```text
propext
Classical.choice
Quot.sound
```

No `sorryAx` is present.  Registries and the global ledger were not changed.
