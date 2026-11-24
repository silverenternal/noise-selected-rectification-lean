# G2-2 affine aligned coupled/projected-window handoff evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.lean`

## Focused replay

Command:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedCoupledProjectedWindowHandoff20260924.lean
```

Result: passed in the serial shared-worktree replay on 2026-09-24.  The
downstream consumer importing this handoff also passed its focused replay.

The printed axiom sets for the four audited declarations are exactly:

```text
propext
Classical.choice
Quot.sound
```

Audited declarations:

- `affineAlignedNormalCenter_eq_zero`;
- `affineAlignedNormalEnvelope_eq_scaleInv_mul_intrinsic`;
- `lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le`;
- `affineAlignedProjectedCoupledNormalConstant_ne_top`.

## Proved content

- the literal projected normal centre at the retained zero-fibre anchor is
  zero;
- `‖y‖ = |lineToScalar y|` on the one-dimensional affine codomain;
- the coupled middleware envelope is pointwise exactly the reciprocal retained
  scale times the intrinsic envelope;
- that exact envelope has a finite bound on the cylinder's literal
  projection-defined `alignedNormalWindow P`;
- the resulting projected coupled normal constant is not `⊤`.

No `sorry`, `admit`, `sorryAx`, or axiom declaration is present in the
artifact.

