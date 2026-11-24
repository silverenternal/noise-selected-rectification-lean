# Continuous live Gram on each actual fixed pivot cell

For C1 Euclidean f, fix I : Finset (Fin m). Work on the subtype of the
existing F-derived normalPivotCell f I; its Gram–Schmidt zero pattern is
constant by definition. Induct over Fin m to prove continuity of every
unnormalized Gram–Schmidt vector. An inactive earlier vector is identically
zero; an active earlier vector has nonzero norm, so its projection quotient
is continuous. Normalize only active vectors, and retain zero inactive ones.
This proves continuity of the actual fixed-pivot normal frame, not a new
supplied smooth frame.

Apply continuous DF to the continuous frame, take entrywise inner products,
and use finite determinant continuity. The existing exact theorem
normalGram_sq_eq_pivotDerivativeGram_det_on_cell identifies this fixed matrix
with the intrinsic normal Gram square. Its nonnegative square root gives
ContinuousOn live normalGram on that cell, including rank-deficient cells.
No kernel equality, normalGram continuity, or coarea theorem is assumed.

This does not glue across pivot changes: pivot cells are Borel, not an open
cover. Global fixed-rank-stratum continuity and nonlinear coarea remain
separate until such a gluing argument is supplied.

## Actual NSR-S endpoint

Specialize the C1 statement to data.forward using hclean.1 : ContDiff R 2
and rewrite data.normalGram via the existing exact rank-selected/intrinsic
normal-factor identity. Derive reciprocal continuity with the existing
strict positivity of the canonical normal restriction, rather than assuming
nonvanishing or continuity. Both conclusions retain the same fixed pivot cell.
