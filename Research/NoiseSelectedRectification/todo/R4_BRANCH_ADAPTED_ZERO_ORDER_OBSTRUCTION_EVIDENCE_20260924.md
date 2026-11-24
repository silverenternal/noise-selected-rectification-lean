# R4 branch-adapted algebraic-kernel zero-order obstruction: evidence

`R4BranchAdaptedAlgebraicKernelZeroOrderObstruction20260924.lean` proves:

```text
h_zero_zero_eq (l y : ℝ) : h 0 0 l y = exp (-1 / 2)
not_integrable_h_zero_zero (l : ℝ) :
  ¬ Integrable (fun y : ℝ => h 0 0 l y) volume
```

Focused verification from the repository root passed:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedAlgebraicKernelZeroOrderObstruction20260924.lean
```

Both printed declarations have only Mathlib's ordinary `propext`,
`Classical.choice`, and `Quot.sound` axiom boundary; there is no `sorry`,
custom axiom, or opaque proof placeholder. The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean` for the
root replay. This is a lower-order scope obstruction only; it does not claim
the still-open positive-order integrability producer.
