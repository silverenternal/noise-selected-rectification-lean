# N2 selected physical inverse: whole-cell Gaussian COV (2026-09-26)

Independent Lean file: `N2SelectedCellPhysicalInverseCOV20260926.lean`.

`selectedCell_gaussianLikelihood_inverseCOV` proves, for every actual
disjointified `nearLevelCanonicalAllocatedCell` and every Gaussian-compatible
prior, that its true `residualGaussianLikelihood` integral against the physical
prior measure equals the integral over the literal `selectedCellChartImage` of
the same Gaussian prior density and likelihood evaluated at
`selectedCellPhysicalInverse`, weighted by `selectedCellInverseJacobian`.
The weight is the reciprocal of the absolute determinant of the actual
nonlinear selected square-chart derivative evaluated at that inverse point.
The canonical local COV certificate makes the determinant strictly positive
on the entire allocated cell. The existing whole-cell inverse image equality
and the forward square COV identify the two integrals. No Euclidean `Xi`
agreement, subcell refinement, or additional transport premise occurs in the
theorem.

`selectedCellPhysicalInverse_contDiffAt` separately proves that the same
topological inverse is `C¹` at every point of the literal selected chart
image, using the certificate's nonzero determinant and the existing
rank-selected partial-homeomorphism inverse regularity theorem.

`selectedCellInverseJacobian_eq_abs_det_fderiv` now proves, on that literal
image, that the reciprocal forward determinant is exactly
`|(fderiv ℝ selectedCellPhysicalInverse w).det|`. The proof differentiates
the local right-inverse identity on the open target and takes determinants.
`selectedCell_gaussianLikelihood_fderiv_inverseCOV` restates the full-cell
likelihood identity with this literal inverse Fréchet determinant.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2SelectedCellPhysicalInverseCOV20260926.lean
exit 0
selectedCell_gaussianLikelihood_inverseCOV axioms: [propext, Classical.choice, Quot.sound]
selectedCellPhysicalInverse_contDiffAt axioms: [propext, Classical.choice, Quot.sound]
selectedCellInverseJacobian_eq_abs_det_fderiv axioms: [propext, Classical.choice, Quot.sound]
selectedCell_gaussianLikelihood_fderiv_inverseCOV axioms: [propext, Classical.choice, Quot.sound]
selectedCellPhysicalInverse_eq_euclideanChart_symm axioms: [propext, Classical.choice, Quot.sound]
selectedCellPhysicalInverse_eq_euclideanLocalInverse_of_germ axioms: [propext, Classical.choice, Quot.sound]
```

The existing N1 joint Jacobian factorisation is typed for
`euclideanRankSelectedProductCoordinateLocalInverse` at a `WithLp 2` product
coordinate `q`, and consumes germ agreement (`hlocal`) with the Euclidean IFT
chart plus `ContDiffAt` there. The selected theorem is typed for
`selectedCellPhysicalInverse` at an ambientized coordinate `w`. The natural
conversion is `q = WithLp.toLp 2 (e.symm w)`, where `e` is the allocation's
canonical target-to-ambient equivalence. A selected-image-wide germ agreement
of strict Euclidean `Xi` at those converted `q` is not supplied by the
canonical grid radius. Thus the N1 factorisation cannot be rewritten into a
whole-cell selected factorisation by a definitional equality; a direct
factorisation for the selected partial inverse, or a locally valid coordinate
conjugacy/factorisation theorem, remains the next analytic atom.

The coordinate conversion itself is now Lean-checked in
`selectedCellPhysicalInverse_eq_euclideanChart_symm`. A second independent
Lean file, `N2SelectedCellConditionalGramFactor20260926.lean`, proves
`haarFactor_mul_selectedCellInverseJacobian_eq_normalGram_of_germ` under
the exact N1-style `hlocal` and `hc1` assumptions at the converted point:

```text
(linearProductHaarFactor (e.trans WithLp.prodContinuousLinearEquiv) : ℝ)
  * selectedCellInverseJacobian ... w
    = normalGramFactor (fderiv ℝ Xi (e w))
```

Here `e` is the Euclidean derivative equivalence at the selected base,
`Xi` is the strict Euclidean local inverse, and `e w` is definitionally
`WithLp.toLp 2 (canonicalTargetToAmbient.symm w)`. The proof transports the
Euclidean germ back to the selected ambient coordinate, differentiates it,
and uses the existing linear-product Haar determinant theorem. Focused
`lake env lean Research/NoiseSelectedRectification/N2SelectedCellConditionalGramFactor20260926.lean`
exits 0; its `#print axioms` is `[propext, Classical.choice, Quot.sound]`.
The N1 theorem
`normalGram_mul_fderiv_localInverse_normDet_eq_tangent_normDet` can consume
the same `hlocal` and `hc1`, but obtaining them for **every** converted point
of the selected image remains the exact all-cell gap. At one valid point,
the normal/tangent algebra is available without a new analytic hypothesis.

The completed result supplies exact fixed-cell physical likelihood transport.
It does **not** establish an epsilon-uniform normal majorant or common
physical `G_q` domination, and it makes no fixed-cell asymptotic claim.
