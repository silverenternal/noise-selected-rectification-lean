# Isolated original-source uniformity: boundary of the current argument

The checked atom is `N2PeriodicIsolatedSourceCountermodel20260927.lean`.
It supplies an abstract open-source model with one isolated root on each
component.  The forward map is the identity in the real fibre, hence has
an exact global inverse and is invariant under component shifts.  The root
source at index `n` has the positive reciprocal-grid radius `1/(n+1)`.
Their union is open and contains every root, but `no_uniform_root_ball`
proves that no positive ball radius around all roots lies in that union.

This is a logical countermodel to an argument using only periodic formulae,
pointwise strict-IFT neighborhoods, and positive original grid sources.
It is **not** a counterexample to uniformity of the literal periodic
`canonicalPhysicalRegion`: the model's domain is a disjoint union, and its
sources are explicitly assigned.  In the literal development, the chart
source is Mathlib's `Classical.choose` strict-IFT neighborhood; periodicity
of the formula and derivative does not presently transport that choice.

The concrete producer still needed is one of:

1. A uniform complete COV certificate for every literal isolated root,
   including containment in each chosen strict-IFT source and all other
   COV fields.  `reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate`
   then bounds the actual least indices.
2. Translation-back invariance of the literal `canonicalPhysicalRegion`.
   The theorem `isolated_original_uniform_ball_of_region_translation_back`
   then transports the actual root-zero source ball.

Neither premise has been proved here.  Existing conditional theorems must
not be reported as unconditional producers of the original union coverage.

Post-registration validation: the complete `lake build` passed 10,461 jobs
and the trusted-boundary check passed without `sorry`, custom axiom, or
opaque source. This validates the countermodel at its abstract scope only.
