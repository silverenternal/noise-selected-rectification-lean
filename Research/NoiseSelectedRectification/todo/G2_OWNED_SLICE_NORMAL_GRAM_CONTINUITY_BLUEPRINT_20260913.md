# Owned inverse-slice normal Gram continuity from actual F-side hypotheses

For NSRSFibreSkeleton data, clean compatibility, local stratum ownership,
and x in stratum alpha, use the already derived rank-stability ball
exists_owned_forward_finrank_range_eq_base_ball and the owned C1 slice ball
exists_owned_c1_inverseTangentSlice_ball. Supply canonicalTargetToAmbient
internally, never as a caller-provided chart equivalence.

Intersect the two positive radii. On this ball the actual inverseTangentSlice
is continuous, lands in the literal stratum alpha, and its forward derivative
rank equals data.normalRank x. Compose the proved cross-pivot rank-locus
continuous normalGram and reciprocal fields with this slice. The resulting
positive radius, ownership, rank statement and two ContinuousOn conclusions
are derived from the F-side input, not assumed as extra certificates.

This closes the owned-slice continuity input without claiming a joint normal
product Jacobian, coarea or global integral budget. Focused build and axiom
checks are required before promotion.
