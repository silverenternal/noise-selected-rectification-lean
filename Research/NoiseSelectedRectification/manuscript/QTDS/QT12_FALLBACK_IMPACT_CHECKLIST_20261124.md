# QT12 fallback: impact checklist for the current working review

2026-11-24. This is a source-level impact audit, not a decision to apply the
fallback, a mathematical refutation of QT12, independent human review, or
approval to submit. The inspected working `main.tex` SHA-256 is
`83c24c608c5ae7b89bc17df60c4dd6e34bfe6720397ee56d0cecd69cfa256c71`;
`parameter-window-review.tex` is
`db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27`;
the working cover-letter SHA-256 is
`61818ecb985e9c2d87b1f7e80daf0951d71db4fe0daaa76588e912b59e4a8c41`.
Line numbers below identify this snapshot, and must be rechecked if it changes.

## Manuscript changes if, and only if, fallback is selected

| Location in `main.tex` | Required treatment |
| --- | --- |
| Abstract, lines 50–51 | Remove the sentence promising the joint parameter–noise and linear–cubic limit; check remaining sentence transitions, abstract length and the 150–250-word journal guidance. |
| Introduction, lines 88–91 | Remove the `sec:parameter-window-review` sentence and edit the following “These additions” wording so it still has an accurate antecedent. Retain the branch-selection and local-map comparison. |
| Existing-results comparison, lines 1817–1829 | Remove the claim that an appendix couples the parameter-window result to selected initial data. Preserve the accurate named prior work and do **not** imply priority for the scalar map or its finite-time scaling. If retaining the displayed family `y²−(1+λ)y`, specify that the manuscript's unperturbed map is its `λ=0` member rather than suggesting a parameterized theorem remains. Preserve the identification of the 2026 preprint as such in the body and the published Martin–Tang–Chialvo and Leonel et al. citations where still relevant. |
| Conclusion, lines 1913–1915 | Remove the parameterized-map and linear–cubic-flow claim. Keep the continuous-profile branch criterion, local-map contrast and statements of the unperturbed limits. |
| Appendices, lines 2587–2590 | Remove the entire parameter-window section, its label, lead paragraph and `\input{parameter-window-review.tex}`. Keep the separately saved source as historical review material outside a final manuscript bundle; do not claim this fallback proves the omitted statement false. |
| Code Availability, line 2610 | Remove the clause referencing the now-absent parameter-window appendix; retain the accurate scope of Lean's selected dominated-convergence/evidence/posterior results, other excluded results, and the qualified conventions. The frozen supplement's wording still differs and owner sign-off remains open. |

Cross-references to `sec:parameter-window-review` outside the omitted fragment
occur at lines 88, 1827 and 2610 and must all be removed. The retained branch
criterion and scalar capture appendix labels use `\ref` and should renumber
when compiled; verify actual output rather than hard-coding “D” or “E”. Check
all `\ref`, citations and the full reference list after renumbering.

## Material that must not be removed simply because QT12 is deferred

The ordinary `g`-map dynamics and `thm:parabolic-crossover`,
`thm:selected-crossover`, selected parity paths, supercritical paths,
shrinking/sub-noise entrance laws, their time-scale table, and Figure 1's
`u/sqrt(1+2tu²)` panel are **unperturbed main-line results**. They are not
the joint perturbed-parameter QT12 theorem. Figures 2 and 3 concern scalar
capture and the same-local-map entrance comparison; neither illustrates the
QT12 parameter window. Their numerical data, labels and captions should not
be removed or reinterpreted merely due to this fallback.

## Review, handoff and exact-version consequences

- In `working-review-draft/cover-letter-review.md:9`, remove only the
  parameter–noise-window claim; retain the already-established background
  attribution and accurate description of the surviving contributions.
- In `README_REVIEW.md:3`, remove the claim that the **fallback manuscript**
  contains the parameter-window result. `QTDS_READER_REVIEW_REQUEST_20261124.md:18`
  already says “if retained”; for a fallback-specific request explicitly say
  QT12 is omitted, not awaiting proof review as part of that manuscript.
  The feedback template's conditional item can remain conditional, but actual
  reviewer identity, receipt and issue closure remain unrecorded.
- Reconcile the portal mapping: the new actual fallback source bundle does
  not need `parameter-window-review.tex` as a build input. Keep the earlier
  file in historical/internal research records; historical review archives
  and audit reports must not be rewritten as though they never contained it.
- Check the author/Lean caption draft's “parameter-window results are outside
  coverage” phrase for the final actual scope; it is an accurate historical
  exclusion but should not suggest an omitted theorem is part of the article.
  Do not alter or approve the frozen Lean ZIP or choose a log publication
  arrangement solely as a consequence of fallback.
- Generate a new exact input manifest and ZIP, rebuild PDF in a clean
  extraction, update `todo.json`, reviewer request, mapping and feedback
  identity with the actual new hashes, and run the full figure/data/build
  checks. The current `check_review_bundle.py` expects a particular review
  PDF filename and embedded manifests; adapt the **fallback-specific copy**
  or keep filenames internally consistent, without changing the currently
  published review snapshot before the decision. A successful build is not
  a substitute for independent mathematical review or author approval.

No manuscript, existing archive, or `todo.json` was edited by this audit.
