# Finite candidate transport: chosen strict-IFT source obstruction

Date: 2026-09-27. Status: **necessary condition and abstract countermodel
proved; actual periodic producer still open**.

`N1PeriodicFiniteCandidateStrictIFTObstruction20260927.lean` takes the finite
head of **actual least-grid sheet source balls** from
`N1PeriodicCanonicalFiniteCandidateSheetCover20260927.lean`. Its
`translated_candidate_certificate_forces_chosen_source_ball` proves that a
complete reciprocal-grid COV certificate at a translated centre with the
base candidate index forces the fixed original-radius ball into the literal
strict-IFT `Classical.choose` source at that translated centre. The finite
head version applies this to every candidate orbit. This is a necessary
input for the existing conditional global-sheet-strip transport theorem,
not a proof that the actual chosen sources have the required covariance.

`finite_core_source_cover_does_not_force_orbit_radius` uses the already
defined shrinking periodic local-source family as a one-candidate abstract
countermodel: the fundamental compact core is covered, every translated
source is open and contains its centre, yet no one radius fits every orbit
source. It refutes the attempted inference from compact fundamental coverage
and pointwise openness alone. It does **not** refute the literal selected
source union for the actual periodic skeleton.

Focused `lake env lean Research/NoiseSelectedRectification/N1PeriodicFiniteCandidateStrictIFTObstruction20260927.lean`
passed. Its three printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` is introduced. The module
is registered in `lakefile.lean`; a post-registration full build and trusted
audit passed: the complete `lake build` finished 10,461 jobs, and
`scripts/check_nsr_trusted_boundary.sh` reported no `sorry`, custom axiom,
or opaque source.
