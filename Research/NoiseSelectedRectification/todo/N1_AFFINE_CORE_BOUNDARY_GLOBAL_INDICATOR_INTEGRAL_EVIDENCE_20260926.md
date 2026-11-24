# N1 affine global core indicator-integral handoff (2026-09-26)

## Verified artifact

`N1AffineCoreBoundaryGlobalIndicatorIntegral20260926.lean` proves
`integral_indicator_affineAnchoredCanonicalCrossImage_iUnion_eq_core_iUnion`.
Given the existing per-canonical-boundary `μ`-null hypotheses, the global
anchored canonical cross-image union and the safe-core union are equal
`μ`-almost everywhere.  For every target normed real vector space and every
observable `f`, the two set-indicator-weighted Bochner integrals are therefore
equal.  The proof uses `integral_congr_ae` and the existing global `ae_eq_set`
interface; no measurability or integrability assumption is smuggled into the
statement, and the Bochner integral convention handles non-integrable
observables uniformly.

## Scope boundary

This is an indicator/integral reassembly middleware only.  It does not prove
candidate coverage, local COV, intrinsic-H¹ to ambient-volume identification,
Hausdorff/coarea transport, physical image transport, or a small-noise
posterior limit.  Those remain explicit caller or blocked interfaces.

## Verification

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreBoundaryGlobalIndicatorIntegral20260926.lean
```

passes.  The printed theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound` through the existing boundary-null imports; no `sorryAx` occurs.

