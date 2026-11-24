# N1 restricted zero-fibre COV obstruction (2026-09-26)

`N1AffineRestrictedZeroFibreCOVObstruction20260926.lean` closes the
restriction interface left by the relative-ball analysis.  For every affine
child-independent COV datum `P`, the ambient corrected measure satisfies

```
(P.correctedExplicitCellMeasure prior epsilon).restrict zeroFibre = 0.
```

Hence any measurable selected set `S` whose physical preimage is contained
in `zeroFibre` has corrected mass zero.  If the exact subsetwise COV predicate
also holds, the corresponding live selected-cell mass must be zero.  This is
a genuine obstruction to obtaining the positive intrinsic slice charge by
restricting the ambient COV measure.  It does not identify ambient volume
with `H¹`, and it leaves the nonlinear Hausdorff/coarea transport as a
separate caller gate.

Focused replay:

```
lake env lean Research/NoiseSelectedRectification/N1AffineRestrictedZeroFibreCOVObstruction20260926.lean
```

passed with only `propext`, `Classical.choice`, and `Quot.sound`.
