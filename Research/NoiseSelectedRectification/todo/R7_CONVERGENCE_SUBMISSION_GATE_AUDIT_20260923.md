# R7 convergence and submission-gate audit (2026-09-23)

## Decision

The current R7 result should be converged around the existing exact-family
manuscript, **not** expanded through further generic Lean interfaces.  The
kernel-checked finite-window sign/square transport is a useful supporting
result, but it does not close the displayed R7 physical-posterior or
priority-to-submission route.  Therefore the honest current disposition is
`proof-supported exact-family draft; submission gate open`.

## What is now checked

| Component | Checked conclusion | Boundary |
| --- | --- | --- |
| `R7IccFinitePositiveBranch20260923` | For `0 < a <= b`, the positive square map pushes the explicitly restricted source measure to the `(2 sqrt t)^-1` target measure on `Icc a b`. | No zero endpoint, full half-line, negative branch, sign-labelled joint law, physical posterior, normalizer, tail, or TV conclusion. |
| `R7FullSignSquarePushforward20260923` | Integral change-of-variables identities for the two nonzero sign branches. | An integral identity alone is not an unrestricted `Measure.map` theorem. |
| `R7FiniteTwoBranchCommonMeasureBridge20260923` | A finite two-branch fixed-normal common-reference model has an explicit normalizer and nonnegative unit-mass density under its stated integrability hypotheses. | It is a fixed normal model, not the R7 physical law. |
| `R7BranchJointPosteriorCommonMeasure20260923` and `R7PhysicalCoordinateL1MapTransport20260923` | Conditional density-TV and coordinate-L1 transport bridges. | Their strict reverse coordinate-to-physical map instance still requires a weighted reconstruction/pullback identity. |
| `R7SelectedRootDensityPartition20260923`, `R7PhysicalCoordinateL1CriticalEndpoint20260923`, and `R7TaggedNaturalReferenceL1Partition20260923` | The literal physical and tagged-natural-reference density half-`L1` identities, their critical decay, and the literal equation-(49) successor-tail identity are now actual R7 theorems. | These are project density functionals; they do not identify conventional manuscript coordinate-TV with signed-measure/setwise TV. |
| `R7PhysicalTaggedDensityL1Agreement20260924` | The physical and tagged-natural half-`L1` functionals for the exact full-posterior/selected-head pair agree, and at critical successors share the equation-(49) tail-over-normalizer value. | The equality is through the shared omitted physical mass, not a reverse coordinate pullback; neither side becomes signed-measure/setwise or manuscript coordinate TV. |
| `R7LogTailSectionBridgeAtom` | Conditional scalar escape/TV bridge for the stated integrable regime. | It does not supply the R7 physical-coordinate identification. |

The original map-interface rows do not by themselves compose into a new
manuscript coordinate-TV theorem. The literal and tagged real-density
partitions are nevertheless now proved for the actual R7 posterior/candidate;
the remaining map-interface boundary is the reverse tagged reconstruction and
weighted pullback needed only for the older coordinate-to-physical API.

## Current replay evidence

Run from `/home/hugo/codes/noise-selected-rectification-lean` on the current
worktree:

```text
lake build FlowAArchitectureProofs
  exit 0; Build completed successfully (9752 jobs)
lake env lean scripts/NSRTrustedBoundary.lean
  exit 0; 13965 VPSP declarations checked
bash scripts/check_nsr_trusted_boundary.sh
  exit 0; no sorry/custom axiom/opaque source
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_convergence.json
  exit 0; 531 cited sources, 1102 import-closure sources, 0 missing, 0 uncovered
```

The checks establish compilation, registered proof-term closure, and citation
coverage.  They do not validate unstated modelling hypotheses, analytic
arguments outside Lean, novelty, or journal category.

## Manuscript convergence check

`manuscript/r2_beta_phase/log_tail_main.tex` now compiles twice on 2026-09-23
to `manuscript/r2_beta_phase/log_tail_main.pdf` (25 A4 pages; SHA-256
`645bed0ad30864c869f17227f39589e996965b3b6a06f1c2501a3927701936c6`).
The log has no citation TODO, undefined-reference, warning, or overfull-box
match under the recorded diagnostic.  Its appendix distinguishes registered
Lean evidence from conventional proof/audit records.  This is a clean
review-draft build, not a submission package: the theorem-level comparator,
physical-coordinate composition, independent-analysis, and journal-evidence
gates remain open.  See `R7_MANUSCRIPT_CONVERGENCE_BUILD_20260923.md`.

## Remaining finite gates before a Q2 submission claim

1. **Conventional-coordinate identification.** The actual physical and tagged
   density half-`L1` bridges are closed. The still-open, stronger task is to
   identify the conventional manuscript coordinate-TV laws with a formally
   specified coordinate reference, including any required zero-branch and
   weighted RN/Jacobian reconstruction. If that identification requires extra
   hypotheses, narrow the displayed theorem.
2. **Analytic proof audit.** Have an independent analyst check the exact
   family proof against the manuscript statement, rather than only the Lean
   interfaces.
3. **Comparator audit.** Finish theorem-page, hypothesis-by-conclusion
   non-subsumption for the final displayed theorem, including the unresolved
   Ellis--Rosen route and the source-limited Hwang route.  A search gap is not
   non-subsumption evidence.
4. **Manuscript cleanup.** Replace the appendix citation TODOs, repair the
   layout diagnostics, build from a clean commit, and archive the resulting
   PDF/hash/log.
5. **Journal evidence.** Select a specific target and record dated
   mathematics-category quartile evidence from the ranking provider used at
   submission.  Until then, `Q2` is a target criterion, not an achieved
   project fact.

No time estimate can responsibly replace gate 1 or the independent audit:
their duration depends on whether the physical-coordinate identification is
true under the displayed hypotheses.  The next work should test that one
concrete composition edge; it has a definite proof-or-counterexample outcome.
