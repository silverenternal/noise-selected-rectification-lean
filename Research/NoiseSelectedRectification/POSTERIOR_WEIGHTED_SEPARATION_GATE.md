# Weighted Posterior Separation Gate

`PosteriorWeightedSeparationGate.lean` records the numerator estimate that a
denominator-only argument misses.  For any measurable source branch whose
contracted centres have squared separation at least `delta`, the full Bochner
numerator is bounded by

\[
K_{c,t}(\delta)\,|1-t|^{-1}
\left(2\,\mathbb E_\gamma\|X\|+\|z\|\right).
\]

The proof uses the actual radial numerator integrand, Gaussian-kernel
monotonicity, and the finite first product-norm moment of the standard planar
Gaussian.  It does not truncate the unbounded source law.  The file also
proves that for every fixed positive separation,
`K(c,1-epsilon,delta) * |epsilon^-1| -> 0`; hence the Gaussian endpoint decay
really dominates the velocity response factor.

These are standard Gaussian domination and Bochner-integral estimates.  They
are reusable proof atoms, not an originality claim and not yet an advected
rectification theorem.
