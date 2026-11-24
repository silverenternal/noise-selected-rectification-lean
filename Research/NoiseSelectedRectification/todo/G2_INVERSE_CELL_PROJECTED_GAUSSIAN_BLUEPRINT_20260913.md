# Actual inverse-cell projected Gaussian estimate

The straight-normal Taylor envelope evaluates `F(x+u)`. It cannot directly
bound the local inverse `Xi(q)`. Instead use the exact IFT identity:

`P_x(F(Xi(q))) = q.fst`, hence
`norm(q.fst - P_x(target)) ≤ norm(F(Xi(q))-target)`.

Orthogonal projection is contractive, so the true likelihood is bounded by
the projected-coordinate Gaussian with no extra residual barrier premise.
This applies throughout the actual chart target wherever Xi equals its
inverse, including nonzero projected coordinates.

Next combine this with the existing same-cell Gaussian COV formula. On a
compact C1 inverse cell, the live determinant times Gaussian prior density
has a finite uniform bound by continuity. This derives a bound on physical
cell mass by the coordinate Gaussian integral; no cellBudget is an input.

The remaining epsilon-power calculation uses linear Haar transport for the
fixed derivative equivalence, a bounded tangent projection, product Fubini,
and Gaussian scaling in rank(DF(x)) variables. The local constant is not a
global intrinsic G_q summability bound. Record the exact downstream formula
and source obligations in evidence, without claiming it already checked.
