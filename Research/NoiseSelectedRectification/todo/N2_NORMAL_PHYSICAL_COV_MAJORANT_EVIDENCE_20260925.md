# Normal-to-physical COV majorant adapter (2026-09-25)

`P2NSRSNormalPhysicalCOVMajorant20260925.lean` adds two kernel-checked
middleware lemmas:

* `integralOn_physical_image_le_pullback_majorant_of_cov` transfers a scalar
  physical-image integral bound from a same-cell COV identity and an
  integrable Jacobian-weighted pullback majorant;
* `integralOn_physical_image_test_mul_le_pullback_majorant_of_cov` gives the
  identical interface for a bounded-test numerator, retaining the same image,
  inverse map, and Jacobian.

The adapter consumes the exact COV identity already proved in
`P2NSRSEuclideanLocalGaussianCOV`; it does not assert that an arbitrary
disjointified allocation cell is a COV image, and it does not invent a
Jacobian or normal-tail bound.  Thus the remaining physical transport inputs
are explicit rather than silently promoted to a global `Spec`.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalPhysicalCOVMajorant20260925.lean
```

Both declarations have trusted dependencies only
`propext`, `Classical.choice`, and `Quot.sound`.
