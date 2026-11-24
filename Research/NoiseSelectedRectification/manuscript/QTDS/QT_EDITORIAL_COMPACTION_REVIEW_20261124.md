# Proof and reference check after editorial compaction

The source snapshot checked is `working-review-draft/main.tex`, SHA-256
`38be2acf30671ca563814b7c76be5cb6d3bbdff63fe947dfa7ab0bac8e0599b4`.
Its TeX inputs and figures were copied to a fresh temporary directory and
compiled three times with `pdflatex -interaction=nonstopmode -halt-on-error`.
All passes succeeded; the resulting PDF has 44 pages and the final log has
no LaTeX warning, overfull box or undefined reference. This is an internal
technical/proof-dependency check, not independent human review or a final
author-approved version.

The changes were compared against `review/main.tex` in the preceding
`QTDS_WORKING_REVIEW_NOT_FOR_SUBMISSION_20261124.zip`:

- The global-selection proof still establishes the sheet limit, the root-cell
  bound, the physical complement bound, the actual evidence limit, division
  by the positive normalizer, weak/BL convergence and the root-cell mass
  estimate. The deleted tightness paragraph duplicates the later explicit
  compact-containment argument. The later proof uses the already established
  evidence limit; it does not assume its own tightness conclusion.
- Section 9 retains `eq:sheet-tail`, `eq:root-tail`,
  `prop:compact-containment`, and the following Gaussian-prior argument for
  extending the small-noise compact bound to the whole fixed interval
  `(0,eps0]`. The removed `eq:numerator-limit` duplicated the Section 8
  bounded-continuous-test argument and had no `\ref`/`\eqref` consumer in
  the checked inputs.
- The deleted normal coefficient and geometric discussion is already
  supplied by the sheet-rescaling proof and `J_S` calculation in Section 7.
  The proof-architecture introduction remains; no local-to-global estimate
  was replaced by an unsupported coarea formula.
- The bounded-profile, fixed-positive-noise conditioning caveat has been
  retained in the conclusion. The independent source comparison, including
  the exact scalar-map precedent and author-report qualifications, remains.
- Scanning `main.tex` and its three explicit input files found 73 labels,
  51 distinct reference targets, no unresolved `ref`/`eqref`/`pageref`/
  `autoref`/`cref` targets, and no duplicate labels. The three-pass TeX build
  independently confirms the checked snapshot's cross-references.

**Precision suggestion:** the replacement sentence in the Section 8 proof
currently attributes the full fixed-interval uniform-tightness argument to
`prop:compact-containment`. That proposition alone is stated for
`0<eps<=eps_delta`; the immediately following paragraph extends it to a
fixed `(0,eps0]` by Gaussian-prior domination for `eps>=eps_delta`. A direct
reference to “Proposition … and the following fixed-interval argument” makes
the source of the full assertion exact. This is an attribution/clarity point,
not a missing proof: both arguments remain present in the checked source.

No claim is made here about the correctness of all unchanged mathematical
proofs, the full-source novelty comparison, the figure generation, the
supplement package, or author and independent-reader approvals. If any input
changes, the reviewed source hash and PDF must be regenerated.
