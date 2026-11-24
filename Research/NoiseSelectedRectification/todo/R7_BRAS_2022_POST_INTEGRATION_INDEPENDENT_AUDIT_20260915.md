# Independent audit: R7 Bras 2022 manuscript integration

Status: **current manuscript paragraph, bibliography, fresh primary-source
replay, and isolated TeX build pass.** This audit establishes no priority,
novelty, exhaustive literature screen, Q2 classification, or submission
readiness. R7 remains `priority_unverified`.

## Object audited

The audit tests the Bras paragraph at
`manuscript/r2_beta_phase/log_tail_main.tex:120`--`:127`, its sole citation
key `Bras2022`, and the bibliography entry at `:242`--`:246`. The source
comparison being integrated is
`R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md`; its prior
independent source check is
`R7_BRAS_2022_DEGENERATE_GIBBS_INDEPENDENT_AUDIT_20260915.md`.

## Fresh source and identity replay

Two author-version PDFs and DOI metadata were retrieved afresh:

```sh
curl -L --fail --silent --show-error \
  'https://api.crossref.org/works/10.3150/21-BEJ1424' \
  -o /tmp/r7_bras_2022_postintegration_crossref_20260915.json
curl -L --fail --silent --show-error \
  'https://api.openalex.org/works/https://doi.org/10.3150/21-BEJ1424' \
  -o /tmp/r7_bras_2022_postintegration_openalex_20260915.json
curl -L --fail --silent --show-error 'https://arxiv.org/pdf/2101.11557' \
  -o /tmp/r7_bras_2022_postintegration_arxiv_20260915.pdf
curl -L --fail --silent --show-error \
  'https://hal.science/hal-03183003/document' \
  -o /tmp/r7_bras_2022_postintegration_hal_20260915.pdf
sha256sum /tmp/r7_bras_2022_postintegration_{arxiv,hal}_20260915.pdf
pdfinfo /tmp/r7_bras_2022_postintegration_arxiv_20260915.pdf
pdfinfo /tmp/r7_bras_2022_postintegration_hal_20260915.pdf
pdftotext -layout /tmp/r7_bras_2022_postintegration_arxiv_20260915.pdf \
  /tmp/r7_bras_2022_postintegration_arxiv_20260915.txt
```

The arXiv PDF is 25 pages, PDF 1.4, with SHA-256
`7f2e77420e86dd43feeaf0c7b7ba5d145aeb6698f1d758a655ca8f6deb5be179`.
The independent HAL rendering is 26 pages, PDF 1.7, with SHA-256
`e0213d9c4294325f523251a5eb0b7a5b3f611d0182e1019fabb3a183f78e7f72`.
Crossref identifies a `journal-article` by Pierre Bras, *Convergence rates of
Gibbs measures with degenerate minimum*, in *Bernoulli* 28(4), published
2022-11-01, DOI `10.3150/21-BEJ1424`. OpenAlex independently identifies the
same title, 2022, *Bernoulli*, arXiv `2101.11557`, and HAL `hal-03183003`.
This supports the current bibliography identity. The manuscript's printed
page range is preserved from the published-record comparator; the fresh
Crossref response has no `page` field, so this audit does not attribute that
pagination to Crossref.

## Paragraph and citation audit

| Manuscript statement | Fresh theorem-text evidence | Audit result |
| --- | --- | --- |
| Bras supplies normalized Gibbs scaling laws at fixed degenerate minima. | ArXiv pp. 5--8, Theorems 3--6 define normalized Gibbs measures and give rescaled convergence in law. Theorems 4 and 6 are the strict-polynomial single- and multiple-well cases. | Accurate at the stated bounded scope. |
| The checked alternatives require an off-ball positive gap or coercivity with one or finitely many minima. | Theorem 3, p. 5, item 2 requires `inf{f(x): ||x|| > delta} > 0` for all `delta>0`; Theorem 4, pp. 6--7, requires coercivity and `argmin(f)={0}`; Theorem 6, pp. 7--8, requires coercivity and a finite displayed `argmin`. | Accurate. Theorem 3's gap itself excludes any additional zero away from the origin. |
| R7's unbounded zero line fails those hypotheses. | For every `delta>0`, R7 has a zero-rate point `(x,0)` with norm greater than `delta`; that contradicts Theorem 3's strict positive infimum. The line also contradicts the one- and finite-minimum hypotheses of Theorems 4 and 6. | Accurate direct-instantiation comparison. |
| The checked conclusions are weak fixed-well scaling limits, not an escape-coordinate TV law. | Theorems 3, 4, and 6 conclude convergence in law under a finite-point rescaling and describe densities proportional to `exp(-g)`. No checked displayed conclusion gives an escaped-coordinate total-variation law. | Accurate at the checked-theorem scope. |
| The paragraph does not state a priority result. | It calls the source a "bounded theorem-page comparison, not a priority statement" and contains no firstness, novelty, Q2, or submission claim. | Accurate and appropriately bounded. |

The current source has exactly one `\cite{Bras2022}` occurrence and exactly
one `\bibitem{Bras2022}` occurrence. The isolated PDF resolves it to item
`[9]`, rendered as Pierre Bras, the exact article title, *Bernoulli* 28
(2022), 2550--2577, and the checked DOI. No citation-key collision or
unresolved-reference condition was found.

## Isolated manuscript replay

The current main source and every local `*.tex` input were copied into a new
temporary directory before building, so canonical auxiliaries and PDF files
were not used as build inputs:

```sh
cp manuscript/r2_beta_phase/*.tex /tmp/nsr-bras-audit/
cd /tmp/nsr-bras-audit
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n -i 'undefined|LaTeX Warning|Citation|Reference|^!|Overfull|Underfull' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

Both passes exited successfully. The final-log diagnostic scan had no
matches. The isolated output is a 12-page A4 PDF titled *Escape
Classifications for a Noncompact Gaussian Small-Noise Family*, with SHA-256
`6926248aceca2db6b0fbb5d9da622a632e4f142281a9984c9c21993c5c7add4b`.
`pdffonts` reports every listed font embedded and subsetted. The hash is a
replay identifier only because PDF metadata can vary between builds.

## Disposition

The current Bras paragraph and bibliography faithfully express the
fixed/finite-minimum boundary established by the checked primary theorem
text. It narrows one comparator class only and leaves the direct joint
hypothesis/joint-conclusion screen incomplete; R7 remains
`priority_unverified`.
