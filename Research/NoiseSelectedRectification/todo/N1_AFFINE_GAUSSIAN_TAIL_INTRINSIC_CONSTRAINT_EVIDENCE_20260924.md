# Evidence: Gaussian-tail intrinsic constraint

Implementation:

`Research/NoiseSelectedRectification/N1AffineGaussianTailIntrinsicConstraint20260924.lean`

Static artifact contains:

1. exact same-cylinder complement Gaussian-marginal theorem;
2. the quantitatively correct complement inequality;
3. positivity of the unit-window Gaussian mass;
4. strict positivity of the affine zero-fibre intrinsic charge.

No `sorry`, `axiom`, or `admit` was added.

Root's serialized focused replay passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineGaussianTailIntrinsicConstraint20260924.lean
```

The three printed endpoint declarations use only the standard project trust
boundary:

```text
propext
Classical.choice
Quot.sound
```

Status: **passed_scoped; registered**.  The registered aggregate build passed
with 9,997 jobs, and the transitive trusted boundary checked 16,382 VPSP
declarations using only the same three foundations.
