# R7 tagged local escape CoV evidence

**Date:** 2026-09-24  
**Status:** `passed` — exact local Bool×Lebesgue reference transport and its global base-reference reassembly.

[R7TaggedLocalEscapeCOV20260924.lean](../R7TaggedLocalEscapeCOV20260924.lean) kernel-checks:

- `raw_restrict_window_split` and `tagged_restrict_window_eq_split`, the exact restriction and
  disjoint positive/negative source decomposition;
- `map_escape_tagged_source_pos` and `map_escape_tagged_source_neg`, which compose the actual
  raw branches with the direct scalar log CoV and preserve their Boolean tags;
- `tag_true_window_eq`, `tag_false_window_eq`, and `candidate_window_split`, the counting-measure
  density algebra for the two tagged windows;
- `fullTransport`, an inhabitant of `R7PositiveWindowTransport A` for every `A > 0`;
- `global`, the resulting exact global base-reference equality.

The proof treats `n = 0` as an empty target window and every successor window through the
origin-touching raw `Ioc` CoV. It invokes no `sorryAx`; its exported declarations audit to
`propext`, `Classical.choice`, and `Quot.sound` only.

Focused registered verification passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7TaggedLocalEscapeCOV20260924.lean
lake build Research.NoiseSelectedRectification.R7TaggedLocalEscapeCOV20260924
git diff --check
```

The registered build replayed 8,841 jobs. The subsequent unified trusted-boundary replay
checked 14,384 VPSP declarations; `check_nsr_trusted_boundary.sh` and `git diff --check`
passed. Coverage snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_tagged_local_escape_cov.json`
records 536 cited sources / 1,139 local import-closure sources / 0 missing / 0 uncovered,
with SHA-256 `5a95f564658ecbc0156b3722438f16cf7b9d86104957f1abbd06fa93728d8a57`.

## Scope boundary

This closes the base-reference `Bool × volume` CoV. It does **not** establish a density formula
for `r7NormalizedFullTaggedTargetMeasure`, the manuscript escape law, `A_n`/cutoff alignment,
any conventional total variation identity, Scheffé step, or `L¹` limit. Existing project-defined
physical half-`L¹` statements remain separate objects.
