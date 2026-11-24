# QTDS Lean supplement: reproducible handoff and unresolved publication decision

Status: **internal preparation, awaiting author and Lean-owner sign-off**.
The author identified the responsible person but has not yet approved the
exact final archive, contact metadata, public access arrangement, or
coverage wording. This record does not authorize submission or publication.

## Exact files and observed gap

- The frozen source candidate is `QTDS_Online_Resource_1_Lean_Source_Candidate.zip`,
  SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
  Its root README gives the proposed article metadata, identifies the 95
  Lean modules, specifies the two verification commands, and lists the
  formalization limits. The author names and corresponding email printed in
  that README remain subject to final author confirmation.
- The source README names package-level files
  `verification/lean_build_replay_20261025.log` and
  `verification/trusted_boundary_replay_20261025.log`, but the source ZIP
  contains no `verification/` directory. Its source can still be rebuilt
  independently, but a recipient of only that ZIP cannot open those named
  historical logs by their indicated relative paths.
- The separate review-only evidence ZIP is
  `QTDS_LEAN_REPLAY_EVIDENCE_REVIEW_20261124.zip`, SHA-256
  `cada1f66a938000deb9220fcb14813c2f508f367133bb38f967202fb37523cd7`.
  It contains those historical logs, the 2026-11-24 replay logs and its own
  root README. It is **not** currently a publication-ready supplement: its
  README labels it review-only and does not supply all article, journal,
  author, affiliation and corresponding-email metadata. No persistent
  public URL or portal file slot has been confirmed.

## Important extraction collision and tested safe procedure

Both ZIPs have a different root `README.md`. Extracting both with overwrite
enabled into the same folder replaces one README with the other; the source
README is then lost from the extracted source tree. Even without overwrite,
an interactive unzip can prompt or skip unexpectedly. An earlier version of
the evidence ZIP had an ambiguous instruction to unpack both archives in a
common folder; its README has since been corrected to extract only the
`verification/` subtree. The evidence ZIP hash above identifies the corrected
review version, not the earlier hash `51f68c071a8ab023803a5aee928e9c694ab766a666d6f15d7546833b088d221b`.

The following procedure was re-tested against the corrected evidence ZIP on
2026-11-24. Both archives passed `unzip -tq`. Run it from a directory
containing the two named ZIPs; the fresh destination must not already
contain either archive's files:

```sh
review_dir=$(mktemp -d)
unzip -q QTDS_Online_Resource_1_Lean_Source_Candidate.zip -d "$review_dir"
unzip -q QTDS_LEAN_REPLAY_EVIDENCE_REVIEW_20261124.zip 'verification/*' -d "$review_dir"
unzip -p QTDS_LEAN_REPLAY_EVIDENCE_REVIEW_20261124.zip README.md > "$review_dir/LEAN_LOGS_REVIEW_README.md"
```

The source `README.md` remains byte-identical to the original archive
(SHA-256 `ee24db760037c5f8d3a25cc7fc7d5d4bd25319be851fed09fb7221ff8e591e81`),
and the verification paths named by it are now readable. The four extracted
logs were compared byte-for-byte to the project copies. The separately
saved corrected logs README has SHA-256
`27228075ab5bd410ce3f525d661ced5e97f8fae6438902e8f6ce44b5e59b692a`.

| Path under `verification/` | SHA-256 |
| --- | --- |
| `lean_build_replay_20261025.log` | `d10b5352f0f74e26e5ef48be07250920fcadc412f28be36e6d96b6e9178a1605` |
| `trusted_boundary_replay_20261025.log` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` |
| `QT_LEAN_BUILD_20261124.txt` | `e100b4b156862d8a5ef517fb36e41feb8f9a0d0032e6f58f2b6f292eb6de6514` |
| `QT_LEAN_TRUSTED_BOUNDARY_20261124.txt` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` |

The two build logs report 8,750 completed jobs; the two scoped checker
logs report 2,369 checked declarations. Inspection of the archive's
`scripts/QTDSCompanionTrustedBoundary.lean` confirms that it traverses
the reachable axioms of the imported `VPSP` declarations, allowing only
`propext`, `Classical.choice` and `Quot.sound`. The checked archive does
not formalize the whole paper, the new branch-selection/rate criterion,
or the full dynamical path and parameter-window theorems. The logs do not
establish claims outside that stated coverage.

## Reviewable routes, preserving the frozen ZIP when possible

1. **Frozen ZIP plus separately published evidence, if approved.** Keep
   the source ZIP unchanged as Online Resource 1. Prepare a *new final*
   evidence file for the logs with accurate author-confirmed metadata, a
   precise description of its association with the source hash, and a
   concise caption. If supplied as a separate supplement, cite it in the
   manuscript as the next Online Resource and provide its caption; verify
   the portal's actual file slots, naming and grouping. The current review
   evidence ZIP cannot itself be treated as that approved final file.
   Two independent published archives do not automatically share one
   filesystem; an explicit extraction instruction must tell readers to
   extract only the `verification/` subtree as above.
2. **Frozen ZIP plus a persistent external evidence location, if approved.**
   Keep the source ZIP unchanged and place the logs at an author-approved,
   durable, accessible location, with a clear link and hashes. No such
   location is presently established; the private project repository is
   not a public-access location. Check that the final README/caption and
   data/code statement truthfully describe the actual location and how
   readers retrieve the named paths.
3. **Revise the source ZIP only if selected by the authors.** Include the
   logs or correct the path instructions in a new archive. This changes the
   outer archive SHA-256 even if all 95 Lean files remain byte-identical;
   compare contents and dependency pins, replay the exact resulting archive,
   update the manuscript and manifest as needed, and obtain explicit owner
   and author approval of the new identity. The original frozen ZIP must
   remain available for provenance.

The [current official QTDS supplementary-information instructions](https://link.springer.com/journal/12346/submission-guidelines)
say that supplementary files can be grouped in ZIP, should carry article,
journal, author and corresponding-contact metadata, must be cited in text
as consecutively numbered Online Resources with captions, and are published
as received. The instructions do not establish this account's actual portal
slots, acceptability of a proposed exact file arrangement, or whether a
separate logs ZIP will be accepted; check those at submission. If metadata,
coverage, archive content or the manuscript changes after sign-off, issue
new hashes and repeat the affected verification and approvals.

## Additional paths in the frozen coverage note

A further 2026-11-24 inspection found that `COVERAGE_AND_LIMITS.md` also
names `verification/lean_build.log` for the reported 2026-10-23 build and
`verification/trusted_boundary.log` for the reported scoped check. These
are additional paths beyond the two 2026-10-25 replay files named by the
source README. The earlier four-log review bundle and overlay procedure
above **do not supply these two paths**. Both historical files exist in
`outputs/QTDS_Submission_Package/verification/`; they must be preserved as
their own bytes rather than replacing the 2026-10-23 build log with a
later replay. Their SHA-256 values are respectively
`50a7d9cdc8f4b870546e418396bb3dfb150181d2e74ce9837e0879213ac36e45`
and `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79`.
The latter's content is byte-identical to the separately named scoped-check
replay output; content identity alone does not prove the invocation date.
Any final access route should account for **all four paths named across**
the frozen README and coverage note and distinguish each execution by its
actual provenance. Neither the frozen source ZIP nor the earlier four-log
review ZIP was silently changed. Attachment owner and author approval remain
pending.

The generic `verification/trusted_boundary.log` has local mtime 2026-10-23, while the frozen coverage note associates that path with its 2026-10-25 replay. Because its single output line is byte-identical to later checker outputs and carries no timestamp, neither the content nor the mutable mtime conclusively identifies the run. Retain the discrepancy for the owner to resolve; the independent 2026-11-24 replay is separately recorded.
