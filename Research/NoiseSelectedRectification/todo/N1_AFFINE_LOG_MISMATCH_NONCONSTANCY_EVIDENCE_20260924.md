# N1 affine log-mismatch nonconstancy evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/N1AffineLogMismatchNonconstancy20260924.lean`

## Proved declarations

- `affineAlignedPhysicalLogMismatch_pairToPlane_zero`: exact quadratic
  restriction to the actual zero fibre;
- `affineAnchoredStratumCenter_mem_alignedCell`: exact centre membership;
- `pairToPlane_halfRadius_tangent_mem_alignedCell`: both explicit tangent
  witnesses remain in the same actual cell;
- `affineAlignedPhysicalLogMismatch_not_constantOn_cell`: unconditional
  two-point nonconstancy for every real `epsilon`;
- `affineAlignedPhysicalRealCorrection_not_constantOn_cell`: the same result
  for the exact positive real correction and every compatible prior.

## Focused verification

Before the final linter-only cleanup, the command

```text
lake env lean Research/NoiseSelectedRectification/N1AffineLogMismatchNonconstancy20260924.lean
```

completed successfully.  The printed axiom dependencies were exactly:

```text
propext
Classical.choice
Quot.sound
```

The only diagnostics were two unused `simp` arguments, removed afterward
without changing any proposition or proof step.  The root agent must perform
the final serial focused replay and global registration/replay.

## Registered verification

The root serial replay passed after cleanup.  The module is registered in
`lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.  The registered build
completed 9,994 jobs; the transitive trust audit checked 16,341 VPSP
declarations using only the three standard foundations.

## Status

`passed_scoped; registered`
