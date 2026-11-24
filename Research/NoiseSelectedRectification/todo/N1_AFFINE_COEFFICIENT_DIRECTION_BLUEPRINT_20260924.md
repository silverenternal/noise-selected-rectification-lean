# N1 affine coefficient-direction blueprint (2026-09-24)

Status: **passed_scoped after focused serial Lean replay.**

## Problem

The concrete owned tangent base satisfies

```text
volume(base p) = H¹(affineJointImage ... p).
```

The one-time intrinsic consumer needs a right-hand term
`c p.1 * H¹(affineJointImage ... p)`.  Replacing unweighted base volume by
that term is valid only under an additional coefficient inequality.  The
continuous-floor producer supplies `0 < c i` and `c i ≤ intrinsicDensity`,
which point in a different direction.

## Atomic targets

1. For finite positive `area : ℝ≥0∞`, prove

   ```lean
   area ≤ coefficient * area ↔ 1 ≤ coefficient.
   ```

2. Record the exact degenerate cases:
   - zero area makes the inequality vacuous;
   - infinite area makes it equivalent only to `coefficient ≠ 0`.
3. Specialize the finite-positive equivalence to the literal same-pair
   tangent base and cross-image.
4. Give a typed countermodel showing `0 < c ∧ c ≤ density` does not imply
   `1 ≤ c`.
5. Define the actual constructive half Gaussian-over-Gram affine coefficient
   used beneath the local floor existence theorem; prove it is positive,
   strictly below one, and still lies below the actual affine intrinsic
   density.
6. Prove the valid replacement:

   ```lean
   (∀ t ∈ base p, baseWeight t ≤ c p.1)
     → ∫⁻ t in base p, baseWeight t
       ≤ c p.1 * H¹(crossImage p).
   ```

## Decision rule

Do not use unweighted `volume(base p) ≤ c p.1 * H¹(crossImage p)` unless
`1 ≤ c p.1` or a degenerate area case is proved.  Keep the real tangent
density in the integral and prove its pointwise upper bound by `c p.1` on the
same base.

## Promotion boundary

This middleware identifies the correct coefficient direction.  It does not
produce the required baseWeight bound for every pair and does not turn an
index-dependent weighted density into the original common posterior density.
