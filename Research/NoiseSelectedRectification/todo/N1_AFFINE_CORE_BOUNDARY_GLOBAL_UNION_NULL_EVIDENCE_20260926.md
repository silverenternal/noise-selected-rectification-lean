# N1 affine core-boundary global-union nullity evidence (2026-09-26)

## Lean source

`Research/NoiseSelectedRectification/N1AffineCoreBoundaryGlobalUnionNull20260926.lean`

## Closed statements

* `affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_subset_discrepancy`
  proves set-theoretically that the difference between the union of all
  anchored canonical cross-images and the union of all safe-core cross-images
  is contained in the union of pairwise cross-image/core discrepancies.
* `measure_affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_eq_zero`
  combines that inclusion with the existing countable pairwise nullity theorem;
  under `∀ k, μ (affineCanonicalBoundaryRemainder ... k) = 0`, the global
  cross-image union/core-union difference has `μ`-measure zero.

This is an a.e. set-level reassembly handoff only. It does not establish
coverage, local COV, Hausdorff/coarea transport, H¹-to-ambient identification,
or a physical numerator identity.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreBoundaryGlobalUnionNull20260926.lean
```

Focused replay reports only `propext`, `Classical.choice`, and `Quot.sound`.
The module is registered in `lakefile.lean` and must be included by the
trusted-boundary/coverage audits.

The same module also proves
`ae_eq_affineAnchoredCanonicalCrossImage_iUnion_affineAnchoredCanonicalCoreCrossImage_iUnion`:
using the core-subset-cross-image inclusion, the two global unions are equal
almost everywhere under the same boundary-null hypotheses. This is an
indicator/integral reassembly interface only; no physical transport follows.
