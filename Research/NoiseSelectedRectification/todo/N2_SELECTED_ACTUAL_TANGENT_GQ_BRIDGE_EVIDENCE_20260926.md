# Selected inverse to N1 tangent and `G_q`: focused evidence

The independently checked Lean file
`N2SelectedCellActualTangentGqBridge20260926.lean` proves two pointwise results
on the actual selected chart image.

1. `selectedCellInverseJacobian_eq_actualTangent_over_normal` identifies the
   Haar-corrected selected inverse Jacobian with
   `normalGramFactor (actualTangentMap data hclean x p) /
   normalGramFactor (canonicalNormalRestriction B)`, where `B` is the **live**
   residual derivative at the strict Euclidean inverse image. It composes the
   selected determinant identity in `N2SelectedCellConditionalGramFactor20260926`
   with the N1 differential factorization in `P2ActualInverseTangentJacobian`.
   The selected coordinate's membership in the Euclidean chart target is
   derived from `selectedCell_euclideanCoordinate_mem_chart_target`.
2. `selectedCellJacobian_gaussian_le_closedGridGq` transfers the exact selected
   Jacobian times its Gaussian prior weight to the literal
   `closedGridDerivedIntrinsicGqIntegrand` at the corresponding zero-normal
   point. It uses N1's explicit `HasActualInverseSameCellDistortion` estimate,
   positivity on the literal stratum, and the proved principal-term floor.

Both statements require the strict Euclidean `localInverse` to agree as a
**germ at the selected coordinate** with the topological selected inverse.
That premise is known at the selected base coordinate, by
`eventuallyEq_euclideanLocalInverse_euclideanChart_symm`, but the current
canonical allocation does not establish it at every coordinate in the full
selected image. `N2SelectedCellEuclideanInverseAgreement20260926` explicitly
isolates the missing containment of that image in an agreement ball. Chart
target membership alone is insufficient: a strict inverse theorem supplies a
local inverse germ, not equality with the chart inverse throughout its target.

The `G_q` bound additionally needs `HasActualInverseSameCellDistortion`; this
is the substantive quantitative estimate, comparing the live
tangent-over-normal factor and Gaussian weight with the zero-normal principal
term at the same cell. `G_q` integrability by itself does not imply this
pointwise bound (see the scalar counterexample in
`N1GenericActualInverseGqDominationBoundary20260925`). Consequently these
theorems are a precise conditional bridge, not a full-section unconditional
budget or integrability result. The selected inverse's **own** normal Gram
identity does hold on the full selected image without the germ premise, by
`N2SelectedCellIntrinsicInverseGram20260926`; the N1
`actualTangentMap` identification is what requires further geometry.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2SelectedCellActualTangentGqBridge20260926.lean
```

Result: exit 0. `#print axioms` for both theorems reports only `propext`,
`Classical.choice`, and `Quot.sound`; neither theorem depends on `sorryAx`.
