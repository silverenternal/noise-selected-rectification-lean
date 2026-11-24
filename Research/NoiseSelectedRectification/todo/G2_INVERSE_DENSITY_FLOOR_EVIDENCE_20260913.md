# Actual live inverse density floor

P2NSRSInverseDensityFloor.lean proves the actual ambientized inverse
phi=Xi∘e has derivative id at e.symm(p0). Here e is the literal derivative
of the rank-selected coordinate at the physical base point, so the chain
rule cancels its true inverse; the square COV determinant is one.

It then derives a positive lower bound for
abs(det Dphi(e.symm p))*prior.normalizingConstant*gaussianWeight(Xi p)
on a positive-radius target closed ball. Owned-cell C1 regularity and the
strictly positive actual Gaussian prior density imply continuity and a
positive neighborhood floor. Neither determinant invertibility nor a lower
density certificate is supplied by the caller. This is the live multiplier
used in actual Gaussian-prior COV, not a substitute frozen density.

Both endpoints pass focused Lean checks, normal OLean emission and the
standard-three-axiom check in
`todo/G2_INVERSE_DENSITY_FLOOR_CHECK_20260913.log`. The local floor alone
has no cross-cell intrinsic G_q control.
