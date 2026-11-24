# R7 fixed-matrix scaled normalizer identity (2026-09-19)

## Registered artifact

`R7FixedMatrixScaledNormalizerIdentity20260919.lean` is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

## Verified statements

For a fixed invertible real matrix `A : Matrix (Fin q) (Fin q) ℝ`, positive
precision `s`, and arbitrary centre `c`, the module defines the literal
physical fibre mass

```text
fixedMatrixPhysicalNormalizer A s c
  = ∫ x, affinePrecisionKernel A s c x
```

and proves the exact finite-scale identity

```text
(sqrt s)^q * fixedMatrixPhysicalNormalizer A s c
  = (2*pi)^(q/2) * |det A|⁻¹.
```

The proof is kernel-checked from the existing affine Gaussian integral and
the exact cancellation of `(sqrt s)^q` against the precision normalizer.  An
expanded `/ |det A|` form is also proved.

## Scope/disposition

This is a fixed-matrix finite-dimensional atom.  It does not identify an
`x`-dependent matrix field, nonlinear NSR-S fibre, moving phase, or the scalar
critical-root normalizer.  Therefore it is evidence toward the R7 physical
matrix bridge only; it does not close the R7 parent gate.

## Validation

The standalone module passes `lake env lean`; the full build and trusted
boundary replay are required after integration.
