# R4 branch-adapted algebraic kernel: positive mass evidence

Date: 2026-09-24

`R4BranchAdaptedAlgebraicKernelPositiveMass20260924.lean` proves the first
finite-positive-normalizer atom for the literal kernel

```text
h m n l y = exp (-(y^(2m) (y-l)^(2n)) / 2).
```

For arbitrary `m,n : Nat` with `0 < m`, `0 < n`, and arbitrary `l : Real`,
the declarations are:

* `h_pos_on_Icc_zero_one`: `h m n l y > 0` for every `y ∈ Icc 0 1`;
* `volume_Icc_zero_one_pos`: the fixed compact witness has positive Lebesgue
  measure (indeed, volume one);
* `integral_h_pos`: `0 < ∫ y, h m n l y`.

The last proof uses the established
`R4BranchAdaptedAlgebraicKernelIntegrability20260924.integrable_h` and
`integral_pos_iff_support_of_nonneg_ae`.  Nonnegativity comes from the
literal exponential; the positive-measure interval is included in the
function support using the first declaration, and measure monotonicity gives
the required positive support measure.

Focused and registered verification from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedAlgebraicKernelPositiveMass20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPositiveMass20260924
```

Both checks pass.  Its printed axiom boundary is only `propext`,
`Classical.choice`, and `Quot.sound`.

Scope is deliberately limited to finite positive mass.  It does not use or
establish reflection transport, a relative-moment bound, or the assembly of
display (13).
