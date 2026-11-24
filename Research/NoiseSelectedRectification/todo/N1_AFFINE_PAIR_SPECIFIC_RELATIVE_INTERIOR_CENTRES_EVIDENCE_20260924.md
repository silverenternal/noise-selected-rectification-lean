# N1 affine pair-specific relative-interior centres evidence (2026-09-24)

`N1AffinePairSpecificRelativeInteriorCentres20260924.lean` indexes only pairs
with a literal relative-interior centre, proves that mere nonempty cross-image
does not imply that property, rebuilds same-pair local incidence with indices
`(0,k)`, and packages active candidates plus empty inactive candidates into
the cover-aware owned-cover middleware.

Status: `passed_scoped; registered`.  All five focused endpoints use only
`propext`, `Classical.choice`, and `Quot.sound`.  The registered build
completed 10,022 jobs and the trusted boundary checked 16,716 declarations.
The open geometric producer is an exact relative-interior candidate cover;
the repository currently proves the required interior property only for the
first canonical child.
