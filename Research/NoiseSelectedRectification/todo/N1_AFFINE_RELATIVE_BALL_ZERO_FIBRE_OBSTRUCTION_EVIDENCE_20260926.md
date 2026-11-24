# N1 relative-ball / zero-fibre measure boundary (2026-09-26)

The Lean atom `N1AffineRelativeBallZeroFibreMeasureObstruction20260926.lean`
records the exact interface supplied by the relative-ball middleware.  For
sets `C ⊆ ball x r`, the hypothesis
`ball x r ∩ zeroFibre ⊆ core` gives only
`C ∩ zeroFibre ⊆ core`; it does not give `C ⊆ core`.

The theorem `exists_ball_covering_set_with_zeroFibre_core_intersection`
packages this consumer with the producer: for a core point, any set lying in
the producer's selected ball has its zero-fibre intersection inside the core.

The same file proves, for every child-independent affine COV cell `P`,

```
P.correctedExplicitCellMeasure prior epsilon zeroFibre = 0.
```

This follows from the checked identity of the corrected measure with an
ambient volume density and `volume zeroFibre = 0`.  Consequently, restricting
an ambient corrected COV cell to the zero fibre cannot supply the positive
intrinsic `H¹` slice charge.  The generic full-tube containment and the
ambient-volume-to-intrinsic-H¹/coarea transport remain separate caller gates;
this is recorded as a boundary/obstruction rather than promoted to a global
core-COV theorem.

Focused replay:

```
lake env lean Research/NoiseSelectedRectification/N1AffineRelativeBallZeroFibreMeasureObstruction20260926.lean
```

passed with only `propext`, `Classical.choice`, and `Quot.sound`.
