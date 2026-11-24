# QT12 fallback working draft — prepared, not selected

2026-11-24. This is an internal contingency prepared against the current
working review; it does **not** apply the H+6 decision, assert that QT12 is
false, authorize submission, or replace independent human review. The live
working manuscript, its original review ZIP, `todo.json`, portal mapping and
frozen Lean source archive were not modified by preparing this alternative.

## Exact artifacts

- Alternative manuscript directory:
  `../../outputs/QTDS_Submission_Package/working-qt12-fallback-not-for-submission/`.
  It contains editable TeX, the three existing vector figures, the journal
  class, a seven-input SHA-256 list, a fallback cover-letter draft and an
  internal README. The PDF is visibly labelled in its abstract as a fallback
  review copy, not for submission.
- Alternative `main.tex` SHA-256:
  `9577cecc23e9e9feeff1cc253ead9a782a5399af936e2ccbaaaccb092a521444`.
- Alternative 44-page PDF
  `QTDS_QT12_Fallback_Review_NOT_FOR_SUBMISSION_20261124.pdf` SHA-256:
  `8805e472af47ea41b823a9726e23bc9c4bbef511a616f3d4e73d9a88b75a7975`.
- Alternative review ZIP:
  `../../outputs/QTDS_Submission_Package/QTDS_QT12_FALLBACK_WORKING_NOT_FOR_SUBMISSION_20261124.zip`;
  SHA-256 `0aa84a03fa91b8adc7cd0be271f0b5ce7c6744300719030196c4ecd4b835cdba`.
  The ZIP carries the full figure generators and editable sources, numerical
  materials and model-assisted audit documents. To work with the existing
  verification script, it stores the identical fallback PDF as
  `review/QTDS_Working_Review_20261124.pdf`; that PDF itself bears the
  fallback/not-for-submission notice. Historical audit records retain their
  original stated versions and may discuss the omitted QT12 result.
- The source baseline at preparation was the then-live working `main.tex` SHA-256
  `83c24c608c5ae7b89bc17df60c4dd6e34bfe6720397ee56d0cecd69cfa256c71` and
  live review ZIP SHA-256
  `75863012c9ac417e0d19319de22c42bcca8c0711e5d7c6de567f6f4376a41c8d`;
  these were checked unchanged after preparing the fallback.

## Comparison with the impact checklist

| Impact item | Prepared fallback treatment |
| --- | --- |
| Abstract | Removed the parameter–noise linear–cubic statement; remaining abstract has approximately 219 whitespace tokens including mathematical fragments, excluding the visible internal notice. |
| Introduction | Removed the parameter-window appendix description and changed the two-analysis transition to the surviving branch criterion and comparison. |
| Existing results | Kept the 2026 Leonel–Ferreira–Oliveira preprint explicitly identified in the body, published Martin–Tang–Chialvo and Leonel citations, and the no-priority wording. The displayed parameterized scalar family is identified as background and the base map as its `lambda=0` member. |
| Conclusion | Removed the parameter-window claim while retaining continuous-profile branch selection and the locally identical map comparison. |
| Appendix and references | Removed only the parameter-window section, label and input; `parameter-window-review.tex` is not a build input or a file under `review/` in the fallback ZIP. The retained capture and branch appendices renumber in the build. |
| Code Availability | Removed the now-absent parameter-window appendix reference while retaining selected Lean dominated-convergence/evidence/posterior coverage, convention limits, and the other explicit exclusions. The frozen source archive's broader wording and its owner sign-off remain unresolved. |
| Preserved main results | Theorems for unperturbed parabolic and selected crossover, supercritical paths and both entrance scales remain, as do the scalar-capture and branch/local-map results and all three figures. Label scan confirms their expected labels are present. |
| Cover letter and review request | The fallback cover letter omits the parameter-window claim. The ZIP's fallback-specific reader questions say QT12 is omitted while retaining core mathematical questions and identifying the root-box candidate as optional. The source README labels historic audits as historical. |
| Portal mapping and feedback log | Deliberately **not** changed: this alternative has not been selected. If it is selected, refresh the main reviewer request, mapping, feedback identity, all relevant hashes and approvals against the exact chosen version. |

## Verification and limitations

From an exact temporary copy, three `pdflatex -interaction=nonstopmode
-halt-on-error main.tex` passes succeeded. The last output had no warning,
overfull box or undefined reference. Literal source scanning found 73 labels,
141 `ref`/`eqref` uses, no duplicate label or missing referenced label, and no
remaining `sec:parameter-window-review` or `thm:parameter-noise-window-review`
reference. This mechanical check is not a proof or a source-accuracy audit.
The fallback PDF's pages 1, 2, 27, 39, 42, 43 and 44 were rendered at 90 dpi;
the first page, prior-art discussion, declarations and bibliography were
visually inspected, and the affected figure pages were inspected in an
80-dpi contact sheet. No obvious clipping or overlap was observed; this is
not a complete manual inspection of all 44 pages or a final-size approval.

From the 69-entry fallback ZIP, the existing
`manuscript/submission/check_review_bundle.py` passed ZIP integrity, all seven
source and nineteen asset checksums, three fresh LaTeX passes, matching PDF
text, all 44 pages rasterized at 85 dpi, both figure CSVs, and all three
figure renders at 150 dpi on this host. These are technical and visual
consistency checks, not independent human mathematical review. Actual reader
identity, feedback, author declarations, user approval of the exact Lean
supplement/log route and final version remain outstanding. If the fallback
is selected or any input changes, perform the prescribed affected rechecks
and obtain sign-off on the new exact files; do not present this review ZIP as
an approved upload.

## Subsequent coverage-wording change

The live manuscript was subsequently clarified to say Lean proves posterior convergence against each fixed bounded Lipschitz test; the archive's `BoundedLipschitzConverges` definition does not itself state convergence of a supremum BL metric. The backup predates this clarification. If it is selected, synchronize the affected Code Availability and caption wording, rebuild, obtain new hashes, and recheck; this backup has not silently become the current submission draft.

## 2026-11-25 fixed-test wording resynchronization

The fallback remains an unselected internal review alternative. Its Code
Availability and Online Resource 1 caption now align with the latest working
main source `2df40f3e5428de646e6433b1646357b52062a8697a5c5727fa160de6eabec7f2`:
the companion's posterior limit is described for each fixed bounded
Lipschitz test, without asserting that the supremum BL metric itself is
formalized. The live source was not changed. The preceding SHA-256 values
above identify the earlier fallback snapshot; the current alternative is:

- `main.tex`: `503ad30017d7692cb42bade7ae0e0e23909d352e9b04b15b3e1380efe7efe4e2`.
- 44-page fallback PDF: `8725038bb64d1ddc8fc06d83a4c09b99e90b61286689cd832757ec397a536526`.
- 70-entry internal fallback ZIP: `c87afb6f4cf500002ad3d8ad90a0f17cc9ee15ef6ccb7661d982212f4849f06b`.

From that exact ZIP, `check_review_bundle.py` verified seven build and
nineteen extra asset hashes, three LaTeX passes, PDF text, 44 rendered pages
at 85 dpi, both figure CSV files and all three figure renders at 150 dpi on
this host. Pages 1, 43 and 44 were rendered and visually inspected at 100 dpi;
the `not for submission` notice remains on page 1, and no obvious clipping
or overlap appeared on those pages. The earlier complete 44-page visual
inspection applies to its earlier PDF hash, not this revised one. No author,
Lean-owner or independent mathematics-reader approval was obtained. Any
selection, metadata revision or mathematical change still requires the
appropriate rebuild, review and sign-off.
