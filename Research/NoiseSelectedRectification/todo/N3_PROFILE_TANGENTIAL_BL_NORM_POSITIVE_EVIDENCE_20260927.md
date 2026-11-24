# Strictly positive tangential BL first-order coefficient

Date: 2026-09-27. Status: focused Lean theorem closed; N3 remains
`in_progress`.

`N3ProfileTangentialBLNormPositive20260927.lean` proves
`tangentialFirstCorrectionBLNorm_pos` for **every**
`PeriodicSimpleRootProfile`. Thus the exact tangential BL first-order
coefficient from `N3ProfileTangentialExactBLAsymptotic20260927.lean` is
strictly positive, not merely finite.

The explicit witness is
`φ(s) = min (Metric.infDist s (tangentialRootSet profile)) 1`.
The root set equals `g⁻¹({0})`, is nonempty, closed, countable, and proper.
The witness is continuous, takes values in `[0,1]`, and is 1-Lipschitz;
its physical pullback `z ↦ φ z.1` is a unit bounded-Lipschitz test. It
vanishes on every root, so its root coefficient is zero. The normalized
sheet density is everywhere strictly positive, while the witness is
positive at some point outside the root set; its sheet integral `S` is
therefore positive. With positive root total `A` and sheet coefficient
`L`, this witness has `firstCorrection = -A*S/L² < 0`. The supremum defining
the BL norm dominates its positive absolute value.

The theorem gives no profile-uniform numeric lower bound and does not
assert total-variation first variation or uniformity over all ambient
bounded-Lipschitz observables.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialBLNormPositive20260927.lean
```

Exit code 0. `#print axioms` lists only `propext`, `Classical.choice`, and
`Quot.sound`.
