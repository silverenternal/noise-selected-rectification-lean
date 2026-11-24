# Independent audit: R7 Freire--Vargas 2018 manuscript integration

Status: **current manuscript paragraph, bibliography, fresh source replay, and
isolated TeX build pass.** This audit establishes no priority, novelty,
exhaustive-search, journal-rank, or submission-readiness claim. R7 remains
`priority_unverified`.

## Fresh primary and metadata replay

The readable arXiv v2 source was independently recovered with a distinct
user-agent:

```sh
curl -L --fail --silent --show-error \
  -A 'Mozilla/5.0 (Freire Vargas post-integration audit)' \
  'https://arxiv.org/pdf/1511.01527v2' \
  -o /tmp/r7_freire_vargas_postintegration_20260915.pdf
sha256sum /tmp/r7_freire_vargas_postintegration_20260915.pdf
pdfinfo /tmp/r7_freire_vargas_postintegration_20260915.pdf
pdftotext -layout /tmp/r7_freire_vargas_postintegration_20260915.pdf \
  /tmp/r7_freire_vargas_postintegration_20260915.txt
```

The fresh preprint PDF is 17 pages with SHA-256
`632af5539ff3f542ce10727f790be35d923630ce842142eb3abc09dcbf57f8e1`.
Theorem 1 on pp. 1--2 assumes a topologically transitive countable Markov
shift plus a summable potential, bounded variation, and finite Gurevic
pressure. It gives a unique equilibrium state for each `t>1` and accumulation
points as `t -> infinity`. It does not state convergence of the whole
zero-temperature family.

Fresh Crossref metadata was separately checked:

```sh
curl -L --fail --silent --show-error \
  -A 'Mozilla/5.0 (Freire Vargas post-integration audit)' \
  'https://api.crossref.org/works/10.1090/tran/7291' \
  -o /tmp/r7_freire_vargas_postintegration_crossref_20260915.json
sha256sum /tmp/r7_freire_vargas_postintegration_crossref_20260915.json
```

Its SHA-256 is
`1572ddefde19e746d7436534601ec02d9308a9a4b296f28e46233937c6b1402e`.
It confirms R. Freire and V. Vargas, the stated title, *Transactions of the
American Mathematical Society* 370(12) (2018), 8451--8465, and DOI
`10.1090/tran/7291`, matching `log_tail_main.tex:260`--`:266`.

## Paragraph audit

The current paragraph at `log_tail_main.tex:159`--`:166` is supported as follows.

| Manuscript statement | Fresh theorem-text evidence | Audit result |
| --- | --- | --- |
| The source studies normalized equilibrium states on a noncompact countable symbolic state space at zero temperature. | Preprint pp. 1--6 defines equilibrium states on a countable Markov shift; p. 3 notes the whole shift is not sigma-compact; Theorem 1 studies `mu_(tf)` as `t -> infinity`. | Accurate. It deliberately says equilibrium states, not Gibbs states. |
| Its tail hypotheses yield tightness and accumulation points. | Preprint p. 4 says summability implies coercivity. Lemma 1, pp. 7--8, proves tightness using the tail bounds; the proof of Theorem 1, pp. 12--13, proves `(mu_(tf))_(t>1)` tight and then extracts accumulation points. | Accurate shorthand. The full source hypothesis package also includes bounded variation and finite pressure; the manuscript does not state that summability and coercivity alone are sufficient. |
| It supplies no R7 continuous Gaussian zero fibre, degenerating normal direction, escape coordinate, or total-variation law. | The checked theorem concerns symbolic equilibrium states and tightness/accumulation. Its displayed conclusion has none of those R7 objects or outcomes. | Accurate at the checked-theorem scope. |
| Priority remains unresolved. | The paragraph says "leaves priority unresolved" and contains no firstness, originality, novelty, journal-rank, or submission assertion. | Accurate and appropriately bounded. |

The current prose also avoids the earlier potential confusion between an
equilibrium state and a Gibbs measure. The preprint expressly notes that its
main result does not depend on the existence of Gibbs measures for the whole
space.

## Isolated build replay

The current `log_tail_main.tex` and all local input files were copied to a
temporary directory. Two isolated passes completed:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

The diagnostic scan had no matches. The output PDF has SHA-256
`9bf747b007da75f597f19256d0e4dd38d6580fd98964423572a452c740bdc08c`,
title *Escape Classifications for a Noncompact Gaussian Small-Noise Family*,
12 pages, and embedded fonts. Its `.aux` maps `FreireVargas2018` to bibliography
item 13.

## Disposition

The integrated Freire--Vargas paragraph and bibliography accurately state a
tight noncompact symbolic equilibrium-state comparator. The integration does
not claim a general noncompact Laplace theorem or an R7 priority result.
