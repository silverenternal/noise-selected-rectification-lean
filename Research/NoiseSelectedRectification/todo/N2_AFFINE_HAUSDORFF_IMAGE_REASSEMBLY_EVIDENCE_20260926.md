# N2 affine H¹ image reassembly (2026-09-26)

`N2AffineHausdorffImageReassembly20260926.lean` proves the exact countable
reassembly

```text
H¹ (⋃ n, affineEncodedJointImage n)
  = ∑' n, H¹ (affineEncodedJointImage n).
```

The proof transports pairwise disjointness and Borel measurability from the
literal `(i,k)` affine family through `Nat.unpair`, then applies `measure_iUnion`
to `Measure.euclideanHausdorffMeasure 1`.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N2AffineHausdorffImageReassembly20260926.lean
```

Only standard Lean foundations occur in the axiom report. The identity is
allowed to be infinite on the noncompact full tangent axis. It is an affine
positive-instance H¹ reassembly atom; it does not identify generic promoted
allocation cells with inverse-chart images, nor does it provide epsilon-
dependent physical Gaussian transport.
