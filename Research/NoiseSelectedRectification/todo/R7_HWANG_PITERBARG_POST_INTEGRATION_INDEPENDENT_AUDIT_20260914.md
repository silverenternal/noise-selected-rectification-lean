# R7 Hwang/Piterbarg--Fatalov post-integration independent audit (2026-09-14)

Status: **passed for the exact bounded source-comparison wording and the
current manuscript build.** This audit does not establish priority,
originality, an exhaustive literature screen, Q2 fit, submission readiness,
or acceptance.

## Object audited

The audited source is the current canonical
`manuscript/r2_beta_phase/log_tail_main.tex`, specifically lines 120--140.
The comparison evidence used here is limited to:

1. `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`; and
2. `R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`.

The audit asks whether the two new paragraphs accurately state the scopes
recorded there. It does not test whether either source is a complete
literature comparator.

## Source-scope check

| manuscript statement | independently checked source record | result |
| --- | --- | --- |
| Hwang's finite-minimum result requires finitely many nondegenerate minima. | The Hwang record transcribes Theorem 2.1 on printed p. 1179 as requiring `N={x_1,...,x_m}` and nonzero Hessian determinants. | accurate |
| Hwang's manifold result uses finitely many compact smooth minimum components and gives an ordinary weak limit on highest-dimensional components. | The Hwang record transcribes Theorem 3.1 on printed pp. 1179--1182 with precisely that compact-component hypothesis and weak-limit conclusion. | accurate |
| Hwang's checked compactness argument gives a uniform positive normal quadratic bound, and the theorem contains no escape-coordinate or TV conclusion. | The Hwang record explicitly identifies that proof use and records only an ordinary weak-limit conclusion. | accurate at the recorded theorem/proof scope |
| Piterbarg--Fatalov's stated manifold theorem has a compact smooth minimum manifold with strictly positive normal second variation. | The Piterbarg--Fatalov record locates the statement at printed pp. 1167--1168: Section 3.2 says the minimum manifold is compact by Lemma 3.1, and Theorem 3.3 requires a smooth nondegenerate manifold. Direct `pdftotext` replay of retained `r7_pf_mathnet_english_20260914.pdf` independently returned this compactness sentence and Theorem 3.3. | accurate |
| Its boundary theorem has finitely many minimizing boundary points and both checked conclusions are scalar asymptotic expansions. | The Piterbarg--Fatalov record gives condition (C4) and Theorem 3.4 at printed pp. 1169--1172. Direct replay found `C4`'s finitely-many-points condition and Theorem 3.4's asymptotic expansion. Theorem 3.3's displayed leading term is likewise a scalar manifold integral. | accurate |
| Neither checked Piterbarg--Fatalov theorem yields the R7 normalized escape-coordinate TV law. | Both listed source conclusions are scalar expansions in the record and the direct extracted text. No broader non-inclusion claim is made. | accurate at the displayed-theorem scope |

The manuscript's final qualification, "a bounded theorem-page comparison, not
an exhaustive priority result," correctly prevents the source comparison from
being read as a firstness claim.

## Build replay and visual check

An isolated build directory avoided changing canonical manuscript artifacts:

```sh
cd manuscript/r2_beta_phase
pdflatex -output-directory=/tmp/r7_post_integration_audit_20260914 \
  -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -output-directory=/tmp/r7_post_integration_audit_20260914 \
  -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  /tmp/r7_post_integration_audit_20260914/log_tail_main.log
pdfinfo /tmp/r7_post_integration_audit_20260914/log_tail_main.pdf
pdffonts /tmp/r7_post_integration_audit_20260914/log_tail_main.pdf
pdftoppm -f 10 -l 10 -png -r 160 \
  /tmp/r7_post_integration_audit_20260914/log_tail_main.pdf \
  /tmp/r7_post_integration_audit_20260914/page
```

The two compilations completed successfully. The diagnostics search returned
no matches. `pdfinfo` reports 11 unencrypted A4 pages, and every `pdffonts`
entry reports embedded and subsetted fonts. The rendered page 10 was inspected
at 160 dpi: both new paragraphs are wholly within the text block, no text
overlaps, and their continuation ends before the footer. The isolated replay
produced:

```text
log_tail_main.tex  3cf027be77a9519c1c2e52df22a8781442208ff5bbc56c3bfcd329e8b6aa9d40
log_tail_main.pdf  2b68d34d601a477c1a225699c5b674356461936ee81415dac1ab2c2bcfb312ed
```

The PDF hash need not equal an earlier replay because pdfTeX output metadata
can vary; the source hash identifies the exact audited source.

## Scope decision

The current integration accurately reports the two checked source scopes and
its own limited consequence: the displayed compact/finite-minimum scalar or
weak-limit theorems do not directly instantiate the exact R7 noncompact,
coercivity-decaying, normalized escape-law family. It makes no priority,
novelty, general-theorem, Q2, or submission-ready claim. No manuscript or
ledger edit was made by this audit.
