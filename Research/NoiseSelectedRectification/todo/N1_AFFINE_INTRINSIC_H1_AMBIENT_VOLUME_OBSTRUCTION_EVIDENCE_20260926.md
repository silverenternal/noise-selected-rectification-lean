# N1 intrinsic H¹ versus ambient corrected volume obstruction (2026-09-26)

`N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926.lean` formalizes a
finite-piece obstruction to identifying the ambient corrected COV measure with
intrinsic fibre Hausdorff measure.

For `horizontalSegment a b := affineSheetHorizontalParam '' Icc a b`, Lean proves:

- the segment is measurable and is contained in the exact affine zero fibre;
- the horizontal isometry has preimage exactly `Icc a b`;
- `μHE[1](horizontalSegment a b) = volume (Icc a b)`;
- if `a < b`, this intrinsic H¹ mass is strictly positive;
- every `correctedExplicitCellMeasure` is zero on the same segment, because it
  is an ambient two-dimensional volume-with-density measure and the fibre is
  ambient-volume null.

The exported conjunction `positive_intrinsic_h1_zero_corrected_volume` is an
explicit counterexample; `no_correctedExplicitCellMeasure_eq_intrinsicH1`
upgrades it to a measure-level impossibility statement.

This does not prove nonlinear coarea transport or generic physical allocation.
Those remain caller gates / blocked N2 interfaces.

Focused verification:

```text
lake build Research.NoiseSelectedRectification.N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926
```

The focused build succeeds. The two new theorem axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
