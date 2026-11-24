# QTDS Online Resource 2 logs: review candidate and replay

2026-11-24. This is an internal review candidate, **not an approved upload or
a publication**, and no final supplement arrangement has been selected. The
user is responsible for choosing the final arrangement and signing off the
exact materials, metadata and coverage. Email and all article metadata in the
candidate README are provisional. The candidate retains the existing source
archive unchanged; it does not imply that the manuscript has been formalized.

- Frozen source ZIP: `outputs/QTDS_Submission_Package/QTDS_Online_Resource_1_Lean_Source_Candidate.zip`;
  SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
- New logs candidate: `outputs/QTDS_Submission_Package/QTDS_ONLINE_RESOURCE_2_LOGS_REVIEW_CANDIDATE_20261124.zip`;
  SHA-256 `6e434b541504fcbc179adef68c9947a7ede2a110b6ef53af00c52d139eac91a2`.
  It contains a provisional README and six raw log files under `verification/`.
  It is a proposal for comparison, not the final Online Resource 2.
- The earlier four-log internal review ZIP remains unchanged, SHA-256
  `cada1f66a938000deb9220fcb14813c2f508f367133bb38f967202fb37523cd7`.

The frozen source's README refers to the 2026-10-25 replay pair; its
`COVERAGE_AND_LIMITS.md` **also** refers to `verification/lean_build.log`
and `verification/trusted_boundary.log`. All four named historical paths are
absent from the frozen source ZIP and are now supplied using their actual
project-file names, together with the 2026-11-24 replay pair. No log has
been renamed to impersonate a different run. Their SHA-256 hashes are:

| Path under `verification/` | SHA-256 |
| --- | --- |
| `lean_build.log` | `50a7d9cdc8f4b870546e418396bb3dfb150181d2e74ce9837e0879213ac36e45` |
| `trusted_boundary.log` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` |
| `lean_build_replay_20261025.log` | `d10b5352f0f74e26e5ef48be07250920fcadc412f28be36e6d96b6e9178a1605` |
| `trusted_boundary_replay_20261025.log` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` |
| `QT_LEAN_BUILD_20261124.txt` | `e100b4b156862d8a5ef517fb36e41feb8f9a0d0032e6f58f2b6f292eb6de6514` |
| `QT_LEAN_TRUSTED_BOUNDARY_20261124.txt` | `655c613fe0edc5d0a2af8753b913ac8aca56b08af2e33bb9db3f5db3f13e5a79` |

**Provenance issue requiring owner review:** the checked project copy of
`trusted_boundary.log` has filesystem modification time 2026-10-23, whereas
the frozen source coverage note associates that path with its 2026-10-25
replay. Its one-line content is byte-identical to both later trusted-boundary
outputs and contains no timestamp, so it does not independently identify the
run. The frozen note's description and metadata were not silently corrected.
The 2026-10-23 and 2026-10-25 build logs have distinct hashes and remain
separate. All recorded dates, commands and dependency details come from
project provenance; the raw log files alone do not establish all of them.

## Extraction and byte comparison

With both archives in the current directory, the candidate README specifies:

```sh
review_dir=$(mktemp -d)
unzip -q QTDS_Online_Resource_1_Lean_Source_Candidate.zip -d "$review_dir"
unzip -q QTDS_ONLINE_RESOURCE_2_LOGS_REVIEW_CANDIDATE_20261124.zip 'verification/*' -d "$review_dir"
```

On 2026-11-24 those exact extraction operations were tested in a fresh
`/tmp` directory. `unzip -t` passed; all six extracted logs matched their
respective project copies byte for byte. The source archive README had SHA-256
`ee24db760037c5f8d3a25cc7fc7d5d4bd25319be851fed09fb7221ff8e591e81`
both before and after extraction of `verification/*`; all four historical
paths named by the two source notes were present. Do not extract the entire
logs ZIP over the source ZIP: each has a different root `README.md`.

The 2026-11-24 build evidence records fresh-source extraction, manifest-matched
local dependency cache, 8,750 build jobs and a 2,369-declaration scoped check;
see `QT_BUILD_SUPPLEMENT_REVIEW_20261124.md` and the candidate README for the
precise limits. The result is not a full-project trust audit or full-paper
formalization. If a resource arrangement or metadata changes, a new file
and hash must be reviewed, tested, signed and mapped to the actual portal.
