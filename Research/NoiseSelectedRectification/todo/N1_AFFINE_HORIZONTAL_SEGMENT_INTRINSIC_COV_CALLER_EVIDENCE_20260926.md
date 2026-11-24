# N1 affine horizontal segment intrinsic-H¹ COV caller (2026-09-26)

`N1AffineHorizontalSegmentIntrinsicCOVCaller20260926.lean` registers the
one-dimensional affine slice that is available without a nonlinear coarea
theorem.  For `a ≤ b`, the restricted pushforward identity is proved:

```text
map affineSheetHorizontalParam (volume.restrict (Icc a b))
  = (euclideanHausdorffMeasure 1).restrict (horizontalSegment a b).
```

For `a < b`, the source restricted measure has strictly positive total mass,
and the target segment has strictly positive intrinsic `H¹` mass.  The proof
uses the literal isometry of the affine horizontal parametrization and the
already audited Borel preimage identity.  This is an intrinsic one-dimensional
COV instance and a minimal caller for any later physical/coarea transport.

The result does **not** identify the ambient corrected volume-with-density
measure with intrinsic `H¹`; the companion obstruction in
`N1AffineIntrinsicH1VsAmbientVolumeObstruction20260926.lean` proves those
measures disagree on every nondegenerate segment.  It also does not provide
the missing generic nonlinear Hausdorff/coarea transport or cellwise physical
image identification.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineHorizontalSegmentIntrinsicCOVCaller20260926.lean
```

passes with no `sorryAx` in the two exported declarations (only the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms).
