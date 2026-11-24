# Lean replay logs — working evidence, not an approved upload

This optional evidence bundle accompanies, but does not alter, the frozen
`QTDS_Online_Resource_1_Lean_Source_Candidate.zip`, whose SHA-256 is
`ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
Its `verification/` directory contains the two historical files named in
that archive's README, plus the new 2026-11-24 build and scoped-boundary
logs. To avoid overwriting the frozen source archive's own `README.md`,
extract the source ZIP into a review directory and then extract **only**
`verification/*` from this logs ZIP into the same directory. The logs ZIP's
README can be read separately; do not extract it over the source README.
The logs are also available in the project tree; neither ZIP alone
guarantees a persistent public location.

The historical 2026-10-25 run and the new 2026-11-24 run each recorded
`lake build` completing 8,750 jobs and the scoped checker reporting 2,369
declarations. The new run used exact freshly extracted source with nine
locally cached dependencies whose revisions were checked against the
manifest. Logs identify the commands and output; see the internal
`QT_BUILD_SUPPLEMENT_REVIEW_20261124.md` for the inspection details.
They do not prove that the full article, its new branch criterion or its
new orbit theorems is formalized.

This is a review candidate, not a decision to publish a second supplement.
The responsible author must choose a persistent location or an approved
final attachment arrangement and sign off on exact filenames, hashes,
metadata, and coverage. Any alteration of the frozen source archive changes
its identity and requires renewed verification and sign-off.
