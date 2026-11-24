# R7 finite-product zero-fibre nullity — evidence (2026-09-23)

**Status:** focused Lean check passed.

`R7FiniteProductZeroFibreNullity20260923.lean` supplies the standalone
zero-branch atom required when a finite tagged-square reassembly separates
`x < 0`, `x = 0`, and `x > 0`.

For any measurable auxiliary space and measure `ν`, it defines

```lean
zeroXFibre : Set (ℝ × Y) := {z | z.1 = 0}
```

and proves

```lean
volume_prod_zeroXFibre
  (ν : Measure Y) : (volume.prod ν) zeroXFibre = 0

withDensity_volume_prod_zeroXFibre
  (ν : Measure Y) (w : ℝ × Y → ENNReal) :
  ((volume.prod ν).withDensity w) zeroXFibre = 0

map_restrict_withDensity_volume_prod_zeroXFibre_eq_zero
  (ν : Measure Y) (w : ℝ × Y → ENNReal) (f : ℝ × Y → Z) :
  Measure.map f (((volume.prod ν).withDensity w).restrict zeroXFibre) = 0
```

It also instantiates the last fact for the existing two-real-coordinate
`squareSignJointMap`. The proof uses Fubini null sections: every section at
`x ≠ 0` is empty and the sole exceptional base point is Lebesgue-null. The
arbitrary density conclusion follows by absolute continuity, and the map
conclusion by restricting to the null set before mapping.

The theorem is stronger than a finite-window statement (it imposes no
finiteness on `ν`), but it proves only removal of the zero branch. It does
not reassemble the nonzero branches, establish a jointly weighted square COV,
identify a target density, normalize a law, or prove a posterior/TV limit.

Focused command run from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteProductZeroFibreNullity20260923.lean
```

The four printed declarations report only Mathlib's ordinary classical axioms:
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

Registration and full replay are recorded in
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_r7_branches.json` (9,684 build jobs,
13,466 trusted declarations, 531 cited / 1,034 local / 0 missing / 0
uncovered; SHA-256
`6d14fae49781f6013fbe902b8fe577df65b85e789ae23a34423c8f4e0a8b65a8`).
