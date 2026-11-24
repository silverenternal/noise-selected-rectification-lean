# N1 affine no-ambient-ball zero-fibre obstruction (2026-09-26)

Lean source: `Research/NoiseSelectedRectification/N1AffineNoAmbientBallZeroFibre20260926.lean`.

The module proves:

- `no_ambient_ball_subset_zeroFibre`: a positive-radius ambient metric ball cannot be contained in the affine zero fibre, because the ball has strictly positive ambient volume while the zero fibre has ambient volume zero;
- `no_positive_radius_ball_subset_core_of_core_subset_zeroFibre`: the same obstruction applies to every proposed safe core contained in the zero fibre.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineNoAmbientBallZeroFibre20260926.lean
```

The declarations use only `propext`, `Classical.choice`, and `Quot.sound`. This closes a necessary-condition/obstruction boundary for the N1 relative-ball route; it does not provide intrinsic Hausdorff/coarea transport, physical image identification, or a positive cell charge.
