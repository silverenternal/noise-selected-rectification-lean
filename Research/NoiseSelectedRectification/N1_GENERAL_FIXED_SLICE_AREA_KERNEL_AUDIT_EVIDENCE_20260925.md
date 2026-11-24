# General N1 fixed-slice area kernel audit (2026-09-25)

## Result

The fixed-slice area instantiation is kernel-checked for general N1.  The
literal parametrisation is
`P2ActualTangentSliceArea.actualZeroSlice`, namely the actual Euclidean local
inverse with the normal coordinate frozen at its base value.  The source cell
is a positive-radius closed ball in the tangent kernel.

The new theorem

```text
VPSP.N1GeneralFixedSliceAreaKernelAudit20260925.
  exists_actualZeroSlice_compact_cell_area_certificate
```

exports, on one and the same closed-ball cell:

- compactness and Borel measurability;
- continuity and injectivity of `actualZeroSlice`;
- a strict Frechet derivative at every cell point;
- injectivity of every derivative;
- literal membership of every image point in `data.stratum alpha`; and
- the exact rectangular Hausdorff area identity

```text
euclideanHausdorffMeasure n (actualZeroSlice ... '' cell)
  = integral over cell of
      ENNReal.ofReal (normalGramFactor (actualTangentMap ...))
```

Thus the nonlinear map, compact cell, metric Jacobian, and Hausdorff measure
in the conclusion are the actual general-N1 objects rather than an affine
calibration or an abstract placeholder.

## Mathlib audit

`Mathlib/MeasureTheory/Function/Jacobian.lean` provides
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, whose Euclidean source and
target are the same space and whose density is an absolute determinant.  It
does not directly typecheck for a tangent-kernel map into a higher-dimensional
ambient space.

`Mathlib/MeasureTheory/Measure/Hausdorff.lean` supplies the Lipschitz and
antilipschitz Hausdorff image inequalities used in the proof, but no single
ready-made theorem with the required injective rectangular nonlinear area
identity.

The repository already closes that typed API gap without an axiom:

```text
P2FixedChartAreaFormula.
  hausdorff_image_eq_integral_normDet_of_strict_immersion
```

It derives equality from local Hausdorff image comparisons whose distortion
factors tend to one.  Its specialization

```text
P2FixedChartAreaFormula.
  exists_owned_inverseTangentSlice_injective_area_interface
```

checks the strict-derivative, derivative-injectivity, ownership, and exact-area
clauses for the nonlinear inverse tangent slice.  The new audit theorem
combines that interface with
`P2ActualTangentSliceArea.exists_owned_ball_actualZeroSlice_derivative` and
`P2ActualTangentSliceArea.exists_owned_actualZeroSlice_area_formula`, shrinking
once to a common positive closed ball.  Local equality of the inverse slice
and `actualZeroSlice` transports injectivity and strict differentiability to
the literal actual map.

## Kernel check

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1GeneralFixedSliceAreaKernelAudit20260925.lean
```

Output from the final `#print axioms`:

```text
'VPSP.N1GeneralFixedSliceAreaKernelAudit20260925.exists_actualZeroSlice_compact_cell_area_certificate'
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` and no custom area or coarea axiom.

## Scope

This closes the compact fixed-slice area instantiation only.  It does not
claim a normal-tube coarea theorem, tube-volume identity, or global countable
assembly.
