# R7 fixed-matrix candidate audit (2026-09-19)

## Scope

Audited all `R7*Matrix*.lean`, `R7*FixedMatrix*.lean`, and files whose
documentation contains hard-cutoff, soft-cutoff, or fixed-matrix labels.

## Result

No unregistered fixed-matrix hard/soft/cutoff Lean candidate remains.  Every
matching source is already present in `lakefile.lean`; no matching source
contains `sorry` or `sorryAx`.  The latest independent atoms are:

- `R7GeneralMatrixSoftCutoffComparison20260919.lean`;
- `R7GeneralMatrixSoftCutoffQuantitativeBound20260919.lean`;
- `R7GeneralMatrixSoftCutoffTailVanishing20260919.lean`;
- `R7FixedMatrixSoftBranchRatioConvergence20260919.lean`;
- `R7FixedMatrixHardSoftBranchComposition20260919.lean`.

Accordingly this audit records **no-new-proof** for this pass.  It does not
upgrade any R7 parent gate or alter the fixed-matrix scope.

## Second coverage replay

The second pass again found zero unregistered candidates.  Trusted-boundary
and import-closure coverage replay returned 12,671 declarations, 376 cited /
860 closure sources, with zero missing and zero uncovered; `git diff --check`
passed.

## Direct-limit quantitative corollary audit

The direct-limit chain was checked against the existing positive-side
rearrangement, reciprocal-channel bound, inverse-Gram bridge, and manuscript
phase bridge. The quantitative corollaries are already registered through
`R7MatrixPositiveSideRearrangement` and
`R7GeneralMatrixSoftCutoffQuantitativeBound20260919`; no independent
unregistered corollary remains. This pass is therefore **no-new-proof**.

One clean registered corollary was extracted from the direct-limit chain:
`R7FixedMatrixDeterminantCutoffDecay20260919.lean`, exposing the literal
`|det A|` coefficient in the inverse-Gram decay bound.

## Determinant-cutoff candidate pass

A focused search over all R7 determinant/cutoff/inverse-Gram declarations found
all candidates already registered, including the newly extracted explicit
`|det A|` decay corollary. No further clean unregistered theorem was found;
this pass is **no-new-proof**.
