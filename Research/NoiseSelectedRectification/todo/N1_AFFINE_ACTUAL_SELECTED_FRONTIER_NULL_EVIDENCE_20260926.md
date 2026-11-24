# Actual affine selected-cell frontier trace — 2026-09-26

Status: **proved** for the affine-sheet calibration; the fixed-cell weighted
likelihood limit remains open.

`N1AffineSourceSphereFinite20260926.lean` proves that an arbitrary ambient
Euclidean sphere meets the literal affine horizontal zero fibre in at most
two points. Every reciprocal-grid canonical source is an open ambient ball,
so its frontier pullback is finite. The finite predecessor union and the
priority difference in `disjointifyCover` preserve finite frontier trace.
Consequently, for **each actual promoted selected cell** chosen by the
near-level Lindelöf allocation, the frontier trace is finite and has
one-dimensional Lebesgue measure zero. The theorem also transports this
fact through the fixed global affine normal × tangent coordinate
`affineGlobalProductLinearEquiv`; the zero-normal frontier section there is
Lebesgue-null. No replacement cell or selected chart identification is used.

Focused verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineSourceSphereFinite20260926.lean
exit 0
axioms: propext, Classical.choice, Quot.sound
```

This closes the affine boundary-geometry condition identified in
`N3_FIXED_CELL_INDICATOR_STABILITY_EVIDENCE_20260926.md`. To obtain the
weighted exact fixed-cell coefficient, the physical likelihood must still be
transported through this **same** global coordinate, with its actual prior
factor and Jacobian, and an integrable normal Gaussian majorant must be
proved. The null frontier result alone is not a finite-noise limit.
