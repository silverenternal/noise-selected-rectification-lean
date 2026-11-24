# N1 affine horizontal segment observable transport (2026-09-26)

`N1AffineHorizontalSegmentObservableTransport20260926.lean` strengthens the
finite affine intrinsic-H¹ caller. Under `a ≤ b`, for every Bochner target
space and every target observable strongly measurable for the restricted
intrinsic Hausdorff measure, it proves the exact identity

```text
∫ x, f x ∂(H¹.restrict (horizontalSegment a b))
  = ∫ t in Icc a b, f (affineSheetHorizontalParam t).
```

It also proves the corresponding equivalence of integrability before and
after the restricted affine map. The proof rewrites the target measure by
the previously checked restricted pushforward identity and applies Mathlib's
`integral_map` / `integrable_map_measure` to the affine isometry.

This closes observable transport for finite affine segments only. It does
not identify corrected ambient volume with H¹, does not prove a nonlinear
coarea theorem, and does not provide physical allocation image transport.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineHorizontalSegmentObservableTransport20260926.lean
```

passes with no `sorryAx`; exported declarations use only the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.
