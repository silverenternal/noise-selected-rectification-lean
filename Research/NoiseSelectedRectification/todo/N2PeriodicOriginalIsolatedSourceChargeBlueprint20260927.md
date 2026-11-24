# Original isolated-source countable physical charge

`N2PeriodicOriginalIsolatedSourceCharge20260927.lean` defines
`originalIsolatedGridTruncatedTube r` as the countable union of the **literal**
least reciprocal-grid source at each isolated root, intersected with the
physical ball of radius `r` around that root.  It is a subset of the original
`canonicalPhysicalRegion`.

The checked theorem `originalIsolatedGridTruncatedTube_gaussian_rankTwo`
gives an unconditional `O(r²)` standard-Gaussian prior bound for `0 < r ≤ 1/4`.
Its finite coefficient is the product of the normal one-ball bound and the
existing summable integer-root budget.  This is countable physical charging
of the actual sources; the proof uses no common lower bound on their radii,
no translation equivalence of the selected strict-IFT neighborhoods, and no
canonical nonescape hypothesis.

The estimate applies to the radius-truncated root neighborhoods.  It does
not claim a common positive ball contained in every original source, nor
does it by itself identify an off-fibre `G_q` integrand.  Combining it with
the already checked original canonical determinant identities requires a
separate likelihood/Jacobian comparison on the charged set.
