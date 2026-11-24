# G2 periodic isolated rank-selected algebra

## Target

Prove the actual F-derived rank-selected projected-residual derivative has
top range and zero tangent kernel at every periodic isolated root.

## Derivation

The projected-residual derivative is always surjective onto its selected
range.  At an isolated root, the actual periodic derivative is injective, and
the proved kernel identity for `derivativeRangeResidual` transfers that
injectivity to the projected-residual derivative.  Therefore its tangent
kernel is literally bottom.

## Role

This removes the tangent-factor ambiguity from the planned localInverse
equivariance: at isolated roots, only a full normal coordinate remains.  The
remaining coordinate mismatch is the explicit `pi * (-1)^n` normal scale,
not an untracked tangent fibre.

## Boundary

This does not construct the root-to-root normal linear equivalence or prove
localInverse equivariance. It provides only the F-side subspace algebra those
proofs must consume.
