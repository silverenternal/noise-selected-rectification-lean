# R7 fixed-matrix determinant-weight composition evidence (2026-09-19)

Status: **proved scoped atom; `priority_unverified`**.

`R7FixedMatrixDeterminantWeightComposition20260919.lean` adds the exact
composition law for the fixed anisotropic fibre coefficient
`inverseDeterminantWeight A = |det A|⁻¹`:

* `inverseDeterminantWeight_mul` proves
  `weight (A * B) = weight A * weight B` for non-singular square matrices;
* `scaled_composed_weight_eq_product` transports this through the exact
  Gaussian scale cancellation, retaining one common `(2π)^(q/2)` factor;
* `composed_weight_eq_of_equal_abs_dets` proves equality of composed weights
  from stagewise equality of determinant magnitudes.

The focused Lean check and the global trusted-boundary check report no
`sorryAx`; the theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`. This is finite-dimensional matrix algebra and an exact fixed
fibre identity. It does not prove moving-matrix phase asymptotics, density
change of variables, TV convergence, NSR-S posterior identification, or
priority/novelty.

Validation from repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixDeterminantWeightComposition20260919.lean
```
