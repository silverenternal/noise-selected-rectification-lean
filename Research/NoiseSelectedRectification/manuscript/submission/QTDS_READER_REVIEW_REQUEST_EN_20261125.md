# Request for independent mathematical review — draft for the coordinating author

> Historical optional request for the 46-page snapshot. The current 43-page revision and its archive are listed in [the task table](todo.json).

**Preparation only: this request has not been sent, and no review has been
received.** The coordinator should identify an independent reader, supply the
exact files, agree a response date, and send the request personally if
appropriate. This draft is not a submission authorization.

- Proposed independent reader: ____________________
- Sender and actual date sent: ____________________
- Agreed response date and time zone: ____________________
- Manuscript: *Preimage Selection and Parabolic Dynamics on a Noncompact
  Hitting Layer*, working draft for *Qualitative Theory of Dynamical Systems*.

## Version to be reviewed

At preparation, the internal review bundle is
`QTDS_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261124.zip`, SHA-256
`2ace968eabe0c65376696757546c8d0ac9496809f0aab2aa20075baffeee6f00`.
It contains the following matching files:

- `review/main.tex`, SHA-256
  `2df40f3e5428de646e6433b1646357b52062a8697a5c5727fa160de6eabec7f2`;
- `review/QTDS_Working_Review_20261124.pdf`, SHA-256
  `a0489d0e205a0794d81843331258345f8267b7cc155a245782f92790e84f7efb`;
- `review/SOURCE_SHA256.txt`, listing all eight PDF build inputs; editable
  figure sources and supporting, model-assisted notes are also included.

This English request is **outside** that ZIP. Do not insert it into the ZIP
and continue to use the ZIP hash above: any change creates a different
archive. Before sending, recompute the actual archive, source and PDF hashes,
and record precisely what was sent. If the manuscript, figures or scope
change, rebuild and identify the revised snapshot for review. Author details,
email and several declarations remain unconfirmed; the PDF is not an approved
submission version. The optional Lean archive is a separate artifact and its
final inclusion and identity have not been approved. If Lean coverage is
part of the requested review, the coordinator may supply the separately
prepared `QTDS_LEAN_REVISED_COVERAGE_LOGS_REVIEW_NOT_FOR_UPLOAD_20261124.zip`
with SHA-256
`d769f2b40065c0631e2618c9e6874ca0498a3081484fe865d32c150316b8f717`.
This source-and-logs candidate is for review only, is not contained in the
manuscript review ZIP, and has not been chosen or approved for submission.
The earlier frozen source archive is a distinct alternative with SHA-256
`ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`;
it does not itself contain the referenced logs. The coordinator should
identify exactly which artifact is provided, if any. Purely mathematical
review of the manuscript does not depend on receiving a Lean archive.

## Proposed message to the reader

Dear [reader's name],

Would you be willing to independently examine the mathematical claims and
proofs in the attached working manuscript? We would particularly value
identification of missing assumptions, invalid estimates or quantifiers,
unclear claims, and material overlap with known results. Please refer to the
exact version and locations in your comments. The review is requested by
[date and time zone, to be agreed]. The following questions identify the
highest-priority points; the numbered items do not imply that prior checks or
human reviews have already passed.

1. **Global selection and normalization.** Are the physical partition into the
   noncompact sheet, countable root cells and complement, the Gaussian root
   packing, exterior residual gap, limiting normalizer, and all associated
   quantifiers sufficient? Is the joint normal-coordinate limiting law
   normalized correctly? The model-assisted note
   `audit/QT_SELECTION_REVIEW_20261124.md` is context, not independent review.
2. **Branch law and rate.** For the stated continuous profiles, check the two
   branch weights, including a zero set of positive Gaussian measure, and both
   directions of the small-ball criterion for the *whole* second band. Is this
   clearly distinguished from the physical isolated-root cells?
3. **Same local map, different selected laws.** Verify the two profiles meet
   the original hypotheses, agree locally, and have the claimed full one-step
   preimage. Check the strict difference in selected normal laws, fixed finite
   scaled-time marginals and the zero atom of the limiting entrance law; check
   Fig. 3 against its formula and stated numerical accuracy limits.
4. **Parameter–noise window, if retained.** Check that the moving parameter
   is the same in the full-plane likelihood and the iterated map, and that
   compact-uniform two-step Euler estimates, fibre burn-in, likelihood
   comparison and interpolation justify the path-space limit. Check signs and
   time factors for negative, zero and positive parameters. Please compare
   Martin–Tang–Chialvo (2025), DOI `10.1103/73cc-j6mx`, which already studies
   the same scalar map family and finite-time scaling; assess the stated
   contribution of the particular global selection/path coupling.
5. **Supercritical paths and first entry.** Do the estimates control every
   earlier even and odd iterate, the noncompact initial coordinates,
   normalization and the relevant sequences? Are the conditional and
   unconditioned statements and their quantifiers correct, including the
   initial-event argument for the limiting atom?
6. **Consistency across the manuscript.** Are the abstract, introduction,
   conclusion, figures and captions, supplement description and proofs
   mutually consistent? For any material issue, please recommend whether to
   repair, narrow or remove the affected claim.
7. **Prior analytical literature.** Please compare the 1999 Joannides–Le Gland
   author report RR-3675, particularly its posterior and normal-coordinate
   limits, rank/manifold conditions, mixed-dimension discussion and
   noncompact example. The public author report is at
   <https://inria.hal.science/inria-00072997/file/RR-3675.pdf>; the internal
   note `audit/QT_REPORT_IMPLICATION_20261124.md` records questions, not a
   conclusion that the report or the published article is defective. The
   full 2002 published version has not been obtained for theorem-level
   comparison; if accessible, please identify any material differences.
8. **Scalar capture and parity.** Check the inverse-layer recursion, first
   scalar hitting times, distinction between scalar and planar first hits, and
   the uniform boundary `log_3` delay. Fig. 2's shaded bands are projections
   onto the base coordinate, not isolated-root boxes or posterior contours.
9. **Optional root-cell candidate.** If time permits, examine
   `audit/QT13_NONPERIODIC_EXTENSION_AND_SCOPE_20261124.md`: the conditional
   root label, scaled first image, countable-root dominated convergence,
   weight normalization, and the distinction between finite-noise `T=1` and
   an atom at zero after time rescaling. This candidate is **not in the
   current manuscript** and is not claimed as Lean-verified. RR-3675,
   Theorem 5.3 and Corollary 5.5, provide an important finite-regular-root
   normal-Gaussian precedent; please assess applicability without treating
   Gaussian structure alone as a new mechanism. The first-order posterior
   mass of root cells does not by itself establish a second-order expansion
   of the full evidence. If time is insufficient, leave this candidate out
   of the main review.
10. **Boundedness in the exact planar basin.** Please check the hypotheses and
    quantifiers in `audit/QT_BASIN_UNBOUNDED_COUNTEREXAMPLE_20261124.md`:
    the profile `g(x)=x²+x` satisfies the stated map-side profile conditions
    but is unbounded, and an open set has base coordinates tending to zero
    while the fibre escapes. This supporting counterexample does not change
    the present bounded-profile theorem, assert outside novelty, or claim
    that its posterior probability remains positive as noise vanishes.

The Lean companion covers selected identities, geometry, dominated-convergence,
whole-space evidence and posterior interfaces in its stated conventions; it
is not a formalization of the entire article or its new dynamical results.
The archive's named `BoundedLipschitzConverges` definition states convergence
for **each fixed** admissible test; it does not itself state convergence of a
supremum BL metric. Please do not treat a successful build or these
model-assisted notes as a substitute for independent mathematical review.
The exact supplement, its conventions, metadata and access route are still
subject to owner and author confirmation.

For each substantial issue, please identify the page or statement, the
assumptions or argument at issue, and whether a proposed revision requires
re-review. We will record the original comment, author response, changes or
removal, revised version hash, and any subsequent review. Thank you for
considering this request.

Sincerely,

[Coordinating author — name and contact to be confirmed]
