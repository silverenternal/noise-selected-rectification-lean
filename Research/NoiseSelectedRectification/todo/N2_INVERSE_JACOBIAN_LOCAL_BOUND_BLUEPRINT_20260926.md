# Selected-cell inverse Jacobian local bound (2026-09-26)

The direct whole-cell Gaussian COV uses the reciprocal live square-chart
determinant at the selected physical inverse. The canonical reciprocal-grid
certificate gives a positive lower determinant bound on the entire source
ball. The selected cell is contained in that source ball, and its chart
image maps back into the cell. Therefore the inverse-Jacobian coefficient is
pointwise bounded on that image by the reciprocal certificate constant.

This is a true local F-derived estimate, not an epsilon-uniform countable
`G_q` budget: the reciprocal-grid index and hence the local constant may
grow without bound across cells. The dyadic weighted-budget obstruction in
`N2LocalJacobianWeightedBudgetObstruction20260926` remains relevant. If a
countable global `G_q` majorant cannot absorb these constants, this route
cannot be promoted from local COV to a common physical tail.
