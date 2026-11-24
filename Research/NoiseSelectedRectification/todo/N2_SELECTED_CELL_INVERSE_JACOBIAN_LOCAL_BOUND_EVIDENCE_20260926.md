# Selected-cell inverse Jacobian local bound (2026-09-26)

`N2SelectedCellInverseJacobianLocalBound20260926.lean` defines the canonical
determinant floor `c_n = 1/(gridIndex_n+1)>0` for each actual promoted cell.
For every coordinate value in that cell's selected chart image, the physical
inverse lies in the same canonical source ball. The source certificate then
proves the live forward determinant is at least `c_n`, so
`selectedCellInverseJacobian_le_floor_inv` gives the pointwise bound
`selectedCellInverseJacobian(w) ≤ c_n⁻¹`. The theorem is about the actual
selected inverse and actual disjointified cell, not a proxy chart.
The raw determinant-floor inequality is separately exported as
`selectedCellDeterminantFloor_le_forwardJacobian`, so downstream continuity
and integrability proofs can establish nonvanishing without trying to infer
it from an inverse upper bound.

This constant depends on `n`. The theorem supplies no summability of
`∑ c_n⁻¹ B_n`, no epsilon-uniform common `G_q` majorant, and no physical
normal-coordinate integral transport. The existing weighted-budget
countermodel remains a relevant obstruction to inferring those claims from
the unweighted N1 budget.

Focused `lake env lean` exited 0; `#print axioms` for the bound reports only
`propext`, `Classical.choice`, and `Quot.sound`.
