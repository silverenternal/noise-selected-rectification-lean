# QTDS candidate package — historical archives and upload path

**Current route:** prepare the manuscript plus **Online Resource 1** Lean source companion, as instructed by Hugo on 2026-10-23. This is a staging instruction, not a record that all coauthors or the Lean-workstream owner approved the archive.

## Current candidate artifacts

- `QTDS_Main_Manuscript_Source_Candidate.zip` — editable article source, rendered vector PDF, editable SVG art source, and Springer class.
- `QTDS_Online_Resource_1_Lean_Source_Candidate.zip` — selected Lean source/dependency closure, Lake roots for the complete included closure, pinned manifest/toolchain, module map, coverage notes, README, and scoped checker.
- `QTDS_Review.pdf` — review rendering of the article.
- `formal-companion/standalone/README.md` and `COVERAGE_AND_LIMITS.md` — source archive documentation and exact claims boundary.

Upload files in the separate portal slots requested by QTDS. The portal may not accept a ZIP as the main-manuscript submission. Keep a final article source bundle and its Online Resource ZIP together in the handoff record; do not accidentally omit the Online Resource.

## Historical files — do not upload

- `QTDS_PREVIOUS_MIXED_REVIEW_BUNDLE_DO_NOT_UPLOAD.zip` is the old mixed review bundle with an unapproved Lean package and out-of-sync source.
- `QTDS_PREVIOUS_NO_SUPPLEMENT_SOURCE_CANDIDATE_DO_NOT_UPLOAD.zip` reflects the old Path B no-supplement staging choice and does not contain the current manuscript's Online Resource citation.

## Blocking quality gates

The current article with Online Resource 1 plus two numbered and cited summary tables has been rebuilt from the exact source ZIP in a clean extraction. It is 39 A4 pages; the final pass has no unresolved labels/citations, overfull boxes, or LaTeX/package warnings. The review PDF is synchronized to that exact source ZIP. QTDS's current guide states no research-article maximum page/word count; the documented recent-paper sample is 13–103 final-PDF pages (median 31).

The Lean archive is still a candidate. Clean-source replay passes: `lake build` completed 8,750 jobs, and the scoped trusted-boundary checker passed for 2,369 declarations with only the documented axioms. The replay reused the local Lake cache after confirming all nine dependencies exactly match the archive lockfile. Full logs are retained in `verification/`. The current exact resource ZIP and SHA-256 are in `archive_sha256.txt`; author and Lean-owner approval of that exact hash, confirmation that the transcribed author/contact details remain current, and final sign-off remain required. The main manuscript, title page and cover letter still contain author-only fields requiring confirmation (contributions, funding, conflicts, data availability, AI disclosure, approvals/originality and related-version disclosures). Do not remove those gates or describe the package as final until they pass.

See `README.md`, `SUBMISSION_CHECKLIST.md`, `archive_sha256.txt`, `lean_replay_status.txt`, and `../manuscript/QTDS/QTDS_LEAN_SUPPLEMENT_DECISION.md` for status and checks.
