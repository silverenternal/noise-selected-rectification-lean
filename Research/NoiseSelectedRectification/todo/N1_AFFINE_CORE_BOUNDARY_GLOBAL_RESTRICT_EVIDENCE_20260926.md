# N1 affine global boundary restrict handoff (2026-09-26)

## Claim
`N1AffineCoreBoundaryGlobalRestrict20260926.lean` proves
`μ.restrict (⋃ p, affineAnchoredCanonicalCrossImage … p) = μ.restrict (⋃ p, affineAnchoredCanonicalCoreCrossImage … p)`
whenever every canonical boundary remainder is `μ`-null.

## Proof boundary
The theorem applies `Measure.restrict_congr_set` to the already checked global
`ae_eq` theorem from `N1AffineCoreBoundaryGlobalUnionNull20260926`.  It adds no
coverage, COV, Hausdorff/coarea, dimensional identification, physical image,
or posterior assertion.  It is a source-measure handoff usable by later density
and COV reassembly.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreBoundaryGlobalRestrict20260926.lean
-- passed; axioms: propext, Classical.choice, Quot.sound
```

The module is registered in `lakefile.lean` and is included in the transitive
trusted-boundary and coverage audits.
