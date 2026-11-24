# N1 affine tangent-Gaussian physical intrinsic closure evidence (2026-09-24)

## Artifacts

- `N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lean`
- `todo/N1_AFFINE_TANGENT_GAUSSIAN_PHYSICAL_INTRINSIC_CLOSURE_BLUEPRINT_20260924.md`
- `todo/N1_AFFINE_TANGENT_GAUSSIAN_PHYSICAL_INTRINSIC_CLOSURE_SEMANTIC_AUDIT_20260924.md`

## Implemented chain

1. Pair reindexing of the concrete physical owner family.
2. Exact equality of the pair union with the natural union and registered full
   physical cylinder.
3. Finite translated-raw mass of that exact pair-indexed full cylinder.
4. Borelness and pairwise disjointness of that exact family.
5. Constant-one normal-window integral middleware.
6. Exact physical COV plus the rate-one tangent Gaussian local estimate.
7. Exact pointwise intrinsic-density premise for the tangent Gaussian, only
   on the literal pair base where the actual-zero-slice lift identity holds.
8. Coefficient-free physical-union bound by the zero-fibre intrinsic measure.

## Static checks

- No `sorry` or `admit` occurs in the Lean source.
- No new coefficient family occurs in the final theorem.
- All index decoding is through `Nat.unpair_pair`.
- The local and global physical integrands are the same translated weight.
- The pair union is proved equal to the existing full cylinder by
  `Nat.pair`/`Nat.unpair`, rather than merely described as a cover.
- The local and global tangent integrands are the same rate-one Gaussian.
- The module is registered in `lakefile.lean` and the trusted-boundary import.
- `git diff --check` passes for the new artifacts.

## Replay status

`passed_scoped`; registered.  Focused, full-tree, and trusted-boundary replays passed.

Passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lean
```

Every printed theorem audit reports only:

```text
propext
Classical.choice
Quot.sound
```

The final replay built 9,982 jobs and checked 16,150 `VPSP` declarations with
only the three standard Lean axioms.
