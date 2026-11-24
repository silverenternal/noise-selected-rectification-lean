# N1 affine fixed-centre full-cylinder exhaustion semantic audit (2026-09-24)

## Status

`implemented_pending_serial_replay`.

## Literal-object audit

The restricted domain is exactly

```text
affineExplicitProductChart q ⁻¹' (Icc (-R) R ×ˢ univ).
```

The integral uses `affineExplicitFibrewisePhysicalWeight q` against physical
ambient `volume`.  The weight is the already proved translated raw density
`affineExplicitRawDensity (z - q)`.  It is not identified pointwise with the
coordinate coupled density; that density appears only after exact COV.

The centre `q` stays fixed while `R : ℝ` tends to `+infinity`.  No uniformity
in `q` is claimed.

## Analytic audit

The exhaustion theorem uses Mathlib's `AECover` convergence API.  Membership
holds pointwise once `R` exceeds the absolute value of the literal normal
chart coordinate.  Cylinder measurability follows from continuity of the
same chart.

Full physical mass is finite because exact global COV equates it with the
already bounded full-plane coupled-density integral.  The complement theorem
uses this finiteness to justify ENNReal subtraction and proves tail mass tends
to zero.

No explicit Gaussian tail rate, probability normalization, intrinsic
`G_q` comparison, canonical nonescape, or density identity is claimed.
