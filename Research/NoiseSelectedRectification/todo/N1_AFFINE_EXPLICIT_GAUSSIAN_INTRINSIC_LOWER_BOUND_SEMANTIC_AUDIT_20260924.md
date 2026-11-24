# Semantic audit: explicit Gaussian intrinsic lower bound

- The Gaussian mass is the exact first-coordinate marginal already proved for
  `affineExplicitNormalizedPhysicalMeasure qPhysical`.
- `C_R` is exactly `affineUniformNormalDeterminantConstant R` from the same
  physical cylinder theorem.
- The target is exactly the same `intrinsicMeasure qIntrinsic ... zeroFibre`.
- `qPhysical`, `qIntrinsic`, `A`, `hnonescape` and `hne` are passed unchanged.
- The only new operation is valid ENNReal cancellation by finite nonzero
  scalars `ofReal pi` and, for `R>0`, `C_R`.
- No live selected density or posterior identification occurs.

Status: **root serialized focused Lean replay passed; pending registration and full replay**.
