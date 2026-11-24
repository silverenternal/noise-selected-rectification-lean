# Actual inverse COV density floor

Let Xi be the literal metric-coherent local inverse, e its actual forward
coordinate derivative at x, p0 its coordinate of x, and phi=Xi∘e. Prove
fderiv phi (e.symm p0)=id, hence its square COV determinant is exactly one.
The strict inverse derivative is e.symm; the chain rule gives cancellation.

For the actual Gaussian-compatible prior, derive r>0 and c>0 such that on
the target closed ball centered at p0,

  c ≤ |det Dphi(e.symm p)| * priorDensity(Xi p).

Extract Xi's C1 regularity from the owned inverse-cell theorem. Continuity
of Dphi and the positive Gaussian density give a positive neighborhood
floor; use e.symm to transport this to the target and shrink to a closed
ball. Neither Jacobian nondegeneracy nor a density floor is supplied as an
extra caller hypothesis. This complements the inverse residual upper bound
for a future actual rank-order evidence lower estimate. It does not itself
integrate a normal/tangent cylinder or solve the global G_q budget.
