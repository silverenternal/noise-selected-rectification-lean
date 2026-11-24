# QTDS revised Lean source companion — review candidate and replay

2026-11-25 (Asia/Hong_Kong). This is an **internal review alternative**, not
an approved upload, formalization of the complete paper, independent human
mathematical review or Lean-owner/author sign-off. The resource arrangement,
article metadata, author order, corresponding author and default email remain
provisional. The original frozen archive remains unchanged.

## Exact artifact and content comparison

- Original frozen candidate: `outputs/QTDS_Submission_Package/QTDS_Online_Resource_1_Lean_Source_Candidate.zip`, SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
- Revised **not-for-upload** review candidate: `outputs/QTDS_Submission_Package/QTDS_LEAN_REVISED_COVERAGE_LOGS_REVIEW_NOT_FOR_UPLOAD_20261124.zip`, SHA-256 `d769f2b40065c0631e2618c9e6874ca0498a3081484fe865d32c150316b8f717`. The filename retains the work date used when the candidate was first prepared; the final replay recorded here is on 2026-11-25 local time.
- ZIP integrity passed. Original 102 entries versus 108 revised: exactly three original explanatory documents changed (`README.md`, `COVERAGE_AND_LIMITS.md`, `MODULE_MAP.txt`) and six existing historical/replay log files were added under `verification/`. **All other 99 original files are byte-identical**, including all 95 project-local `.lean` files, the scoped checker, Lake file, manifest and Lean toolchain pin. Each of the six added logs was byte-compared with its own project source file.
- Added logs and SHA-256: `lean_build.log` `50a7d9cdc8f4b870546e418396bb3dfb150181d2e74ce9837e0879213ac36e45`; `lean_build_replay_20261025.log` `d10b5352f0f74e26e5ef48be07250920fcadc412f28be36e6d96b6e9178a1605`; `QT_LEAN_BUILD_20261124.txt` `e100b4b156862d8a5ef517fb36e41feb8f9a0d0032e6f58f2b6f292eb6de6514`; `trusted_boundary.log`, `trusted_boundary_replay_20261025.log`, and `QT_LEAN_TRUSTED_BOUNDARY_20261124.txt` all `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79`.

The three revised documents distinguish the archive's actual selected
DCT, whole-space evidence and posterior interfaces from a verbatim
formalization of every manuscript derivation or convention. They explicitly
state that `BoundedLipschitzConverges` quantifies **each fixed**
unit-bounded Lipschitz test followed by a limit, and does not itself state
that the supremum over tests tends to zero. The usual probability-measure
relationship is not claimed to have a formally checked bridge in this
archive. Exact basin, scalar capture, branch criterion/comparison, parameter
window and trajectory/entrance laws remain outside claimed coverage. Constants,
physical radii and unnormalized Gaussian conventions remain qualified.

The generic `trusted_boundary.log` has local mtime 2026-10-23, whereas the
original coverage note associates its path with a 2026-10-25 replay. Its
single output line is byte-identical to later checker outputs and contains no
timestamp. Mutable mtime and raw content do not resolve the historical run
identity; the discrepancy is preserved for owner review. Adding the logs
restores the paths mentioned by the original README and coverage note without
renaming one run to impersonate another.

A further history check found that `formal-companion/COVERAGE_AND_LIMITS.md`
associates the generic path with the 2026-10-23 check, while the later
`formal-companion/standalone/COVERAGE_AND_LIMITS.md` associates the same
path with 2026-10-25. `lean_replay_status.txt` instead identifies the dated
`trusted_boundary_replay_20261025.log` for the later replay. Those logs and
the fresh 2026-11-24 checker output have identical timestamp-free content;
the visible Git history first records these files on 2026-11-24. The older
note is supporting context, not conclusive independent dating. Use the dated
path to describe the documented 2026-10-25 replay, without assigning a
definitive historical execution date to the generic file; the exact revised
archive and its earlier claims remain subject to owner review.

## Fresh-extraction replay of the exact revised archive

The exact `d769f2...18b8f717` ZIP was freshly extracted to
`/tmp/qtds-revised-final-a96z66ys`. The source project's `.lake/build` was
initially absent; only `.lake/packages` was symlinked to this host's local
dependency cache. For each of the nine packages, `git rev-parse HEAD` was
compared to the **extracted archive's** manifest revision and
`git status --porcelain --untracked-files=no` had no tracked changes; both
checks were repeated after the build. This is a pinned-cache replay, **not**
a fresh network fetch of all dependencies. Toolchain: Lean 4.32.1, commit
`f054605aea4b840552cca2e725580bffd1e1b704`; Lake `5.0.0-src+f054605`.

Commands from that freshly extracted directory:

```sh
lake build
lake env lean scripts/QTDSCompanionTrustedBoundary.lean
```

Both exited 0. `lake build` reported `Build completed successfully (8750 jobs)`;
the fresh project output contains 95 project `.olean` files. The scoped
checker reported `QTDS Lean companion trusted boundary checked 2369 VPSP
declarations`. The original archive SHA, revised ZIP SHA, extracted manifest,
Lake file, Lean toolchain and checker file were rechecked unchanged after the
run. This validates only the archive's explicitly documented scope and does
not claim the full project or paper has been formally verified.

Full outputs, retained **outside** the ZIP so that they do not change the
identity being tested:

- `QT_LEAN_REVISED_CANDIDATE_BUILD_20261125.txt`: SHA-256 `14d62f878fb7bb3f7d9070af0398e0d678607ce9111ddf1c751a240552368ee1`.
- `QT_LEAN_REVISED_CANDIDATE_CHECKER_20261125.txt`: SHA-256 `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79`.

Before any submission, the responsible user and all authors must choose the
attachment route, check exact bytes and coverage, settle metadata and the
historical log ambiguity, and approve the exact final artifact. An author
email change or any archive-content change requires a new hash, affected
reverification and renewed sign-off. The actual portal and resource numbering
remain unverified; no material was published or submitted.
