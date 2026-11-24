# R2 moving product-slab cell atom

Status: `passed` for geometric containment and measurability; the R2
moving-slab COV assembly remains `in_progress`.

Starting from the common F-derived inverse-COV radius `r`, set both the fixed
tangent radius and the permitted normal radius to `r / 2`.  For every
`0 < epsilon <= r / 2`, the product

`closedBall p0.fst epsilon x closedBall p0.snd (r / 2)`

maps through `WithLp.toLp` into `closedBall p0 r`.  The common-radius theorem
then supplies the exact local chart target, literal inverse agreement, and
`C1` certificate on the same moving set.  Its `Xi` image is Borel via the
existing local inverse image theorem.

This atom deliberately does not infer a moving-product change-of-variables
identity or an evidence bound.  Those need the actual COV theorem applied to
this scale-dependent Borel set.
