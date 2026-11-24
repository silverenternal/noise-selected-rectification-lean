# Uniform isolated-root coverage by original canonical sources

Owner: `N2PeriodicIsolatedOriginalSourceUniformity20260927.lean`.

Objective: obtain a positive radius `r` such that the *literal original* least-grid canonical source union contains `ball (isolatedPoint n) r` for every integer root `n`.

Known local facts: every isolated root lies in its original source ball; the original source union is open, so every root has a pointwise ball. The periodic forward map, derivative, and strict local-inverse germs transport by source translation and output reflection. A strict inverse germ identity does not identify Mathlib's separately chosen strict-IFT source neighborhoods. The full COV certificate requires its ball to lie inside exactly that chosen source.

Uniform individual original source balls follow from a uniform upper bound on their least reciprocal-grid indices. A uniform complete grid certificate implies that bound and forces a uniform ball inside every selected strict-IFT source. Neither conclusion follows from the existing rootwise germ transport alone. A uniform ball in the *union* could also follow from a suitable translation-back property of the union; the existing compact-core argument provides a root-zero ball but does not prove that property.

Implemented in the owned Lean module:

- `isolated_original_source_ball_subset_region`: the actual least-grid source ball around each isolated root is contained in the original canonical union; its radius is positive.
- `isolated_original_uniform_ball_of_gridIndex_bound`: a uniform upper bound on the *literal least indices* gives a uniform original source-ball radius at every integer root.
- `isolated_uniform_gridIndex_bound_forces_chosen_IFT_source_radius`: such an index bound forces the same uniform ball inside Mathlib's **specific** chosen strict-IFT source at every root. This is the exact missing source condition for the grid-certificate route.
- `isolated_original_uniform_ball_of_region_translation_back`: the root-zero original ball gives a uniform all-root ball if the original source union transports backward under each source translation. The proof verifies the Euclidean translation and distance invariance directly. This is the exact missing union-transport condition for the compact-core route.

The existing affine forward-map conjugacy and local-inverse *germ* transport prove neither selected strict-IFT source uniformity nor union translation-back. A countermodel in `N2PeriodicFullCertificateEquivariance20260927.lean` shows why pointwise chosen source neighborhoods and formula periodicity alone cannot produce a uniform radius. This is a logical obstruction to those inference routes, not a counterexample to uniformity of the actual original canonical union.

Focused validation: `lake env lean Research/NoiseSelectedRectification/N2PeriodicIsolatedOriginalSourceUniformity20260927.lean` exits 0; printed theorem axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
The module is registered in `lakefile.lean`; the post-registration complete
`lake build` passed 10,459 jobs and the trusted-boundary check passed.
