# Evidence: explicit Gaussian intrinsic lower bound

Implementation:

`Research/NoiseSelectedRectification/N1AffineExplicitGaussianIntrinsicLowerBound20260924.lean`

Implemented endpoints:

1. denominator-free `pi * GaussianMass <= C_R * intrinsicCharge`;
2. generic positive-radius explicit lower bound;
3. strictly positive unit-window scalar;
4. packaged positive lower-bound certificate.

No `sorry`, `axiom`, or `admit` is present.

Root's serialized focused replay passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineExplicitGaussianIntrinsicLowerBound20260924.lean
```

The three printed endpoint declarations use only:

```text
propext
Classical.choice
Quot.sound
```

Focused status: **passed**. Registration, full build and transitive
trusted-boundary replay remain root-owned serial steps.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  The trusted boundary checked
16,487 VPSP declarations; status is `passed_scoped; registered`.
