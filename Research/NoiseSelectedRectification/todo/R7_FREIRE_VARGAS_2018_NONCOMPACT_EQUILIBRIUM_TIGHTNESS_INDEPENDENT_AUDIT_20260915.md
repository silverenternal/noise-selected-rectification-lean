# Independent audit: R7 Freire--Vargas 2018 noncompact equilibrium comparator

Status: **independent preprint and bibliographic replay pass after an
equilibrium-versus-Gibbs terminology repair.** This audit reviews only
`R7_FREIRE_VARGAS_2018_NONCOMPACT_GIBBS_TIGHTNESS_COMPARATOR_20260915.md`.
It makes no priority, novelty, exhaustive-search, journal-rank, or submission
claim. R7 remains `priority_unverified`.

## Independent recovery

The source was independently downloaded as arXiv v2 with a distinct user-agent:

```sh
curl -L --fail --silent --show-error \
  -A 'Mozilla/5.0 (Freire Vargas independent audit)' \
  'https://arxiv.org/pdf/1511.01527v2' \
  -o /tmp/r7_freire_vargas_independent_20260915.pdf
sha256sum /tmp/r7_freire_vargas_independent_20260915.pdf
pdfinfo /tmp/r7_freire_vargas_independent_20260915.pdf
pdftotext -layout /tmp/r7_freire_vargas_independent_20260915.pdf \
  /tmp/r7_freire_vargas_independent_20260915.txt
```

The fresh PDF is 17 pages with SHA-256
`632af5539ff3f542ce10727f790be35d923630ce842142eb3abc09dcbf57f8e1`,
matching the comparator record. A separate Crossref response for
`10.1090/tran/7291` has SHA-256
`1572ddefde19e746d7436534601ec02d9308a9a4b296f28e46233937c6b1402e`
and confirms the published Freire--Vargas 2018 bibliographic fields.

## Theorem-scope audit

| Comparator assertion | Independent primary-text evidence | Result |
| --- | --- | --- |
| The model uses a countable noncompact symbolic state space. | Preprint pp. 3--6 defines a countable-alphabet Markov shift; p. 6 says the whole shift is not sigma-compact. | Accurate. |
| Theorem 1 provides normalized equilibrium states and zero-temperature accumulation points. | Preprint pp. 1--2, Theorem 1: each `t>1` has a unique equilibrium state `mu_(tf)` and the family has accumulation points as `t -> infinity`. | Accurate. It says accumulation points, not convergence of the entire family. |
| Summability provides coercivity and tightness. | Preprint p. 4 says summability implies coercivity. Pages 7--8, Lemma 1, prove tightness for compact-subshift equilibrium states; pp. 12--13 pass the tail bound to `(mu_(tf))_(t>1)` and conclude tightness before obtaining accumulation points. | Accurate. |
| The source does not give R7's escape law. | The checked Theorem 1 outcome is tightness plus accumulation points. Its model is symbolic, with no finite-dimensional Gaussian likelihood, transverse coefficient, escape coordinate, or total-variation conclusion. | Accurate at the checked-theorem scope. |
| The record does not claim a general literature exclusion. | Its boundary says only that this one theorem closes the stated source class and does not prove absence of a direct normalized noncompact escape theorem. | Accurate. |

## Terminology repair

The source abstract and introduction state that its results do not depend on
the existence of Gibbs measures. The earlier record's phrase
"equilibrium/Gibbs-measure" could wrongly imply that its Theorem 1 assumes or
produces a Gibbs measure. The record has been repaired to call it a normalized
**equilibrium-state** comparator, retaining "Gibbs" only as contextual search
terminology. This correction does not change the comparison: its proven
tightness still differs from R7's escaping exact family.

## Disposition

The repaired comparator is supported by a fresh theorem-text replay. It
documents normalized equilibrium measures on a noncompact symbolic space that
are kept tight by coercivity and summability; it does not cover R7's
finite-dimensional escaped-coordinate law.
