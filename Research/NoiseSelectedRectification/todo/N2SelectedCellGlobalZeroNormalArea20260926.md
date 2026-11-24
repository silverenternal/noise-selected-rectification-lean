# Whole selected zero-normal section: checked area bridge

`N2SelectedCellGlobalZeroNormalArea20260926.lean` defines the full section

`T = {t | (p₀.fst, t) ∈ e '' selectedCellChartImage}`.

There is no radius cutoff in this definition. The set is measurable because the actual selected chart image is measurable, `e` is a continuous linear equivalence, and coordinate insertion is continuous.

The checked set identity is

`selectedCellEuclideanInverse(p₀.fst, ·) '' T = nearLevelCanonicalAllocatedCell ∩ zeroFibre`.

The forward direction uses the selected inverse/zero-normal equivalence from `N2SelectedCellZeroNormalTrace20260926.lean`; the reverse direction uses the exact inverse image of the allocated physical cell from `N2WithinCellAffineGap20260926.lean`. Thus the left side of the final theorem is the literal Hausdorff measure of the selected physical zero cell.

`selectedZeroNormalSection_physical_zero_cell_hausdorff_area` applies `P2FixedChartAreaFormula.hausdorff_image_eq_integral_normDet_of_strict_immersion` to this entire `T`. Continuity and strict differentiability at every point follow from `selectedCellPhysicalInverse_contDiffAt`; Jacobian continuity follows from the continuous derivative and the norm determinant Gram identity. Injectivity on the section follows from the chart right inverse on its actual target.

Derivative injectivity is also derived on the full section. The certified positive cell determinant floor makes the square-chart derivative nonzero; `selectedCellInverseJacobian_eq_abs_det_fderiv` transfers that to the physical inverse derivative. Its derivative is injective by the norm determinant criterion. The frozen tangent insertion has derivative `euclideanProductInr`, which is injective. The chain rule transfers both injectivities to the frozen selected inverse. Thus the final theorem has **no extra geometric hypothesis** beyond the existing skeleton, clean/ownership/nonescape data, and nonempty zero fibre. This argument does not use the local tangent radius or identify the density with the N1 strict Euclidean inverse outside an agreement germ.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2SelectedCellGlobalZeroNormalArea20260926.lean
exit 0
selectedZeroNormalSection_inverse_image_eq_physical_zero_cell axioms: [propext, Classical.choice, Quot.sound]
selectedZeroNormalSection_inverse_injOn axioms: [propext, Classical.choice, Quot.sound]
selectedZeroNormalSection_inverse_continuousOn axioms: [propext, Classical.choice, Quot.sound]
selectedCellPhysicalInverse_fderiv_injective axioms: [propext, Classical.choice, Quot.sound]
selectedZeroNormalSection_inverse_fderiv_injective axioms: [propext, Classical.choice, Quot.sound]
selectedZeroNormalSection_physical_zero_cell_hausdorff_area axioms: [propext, Classical.choice, Quot.sound]
```
