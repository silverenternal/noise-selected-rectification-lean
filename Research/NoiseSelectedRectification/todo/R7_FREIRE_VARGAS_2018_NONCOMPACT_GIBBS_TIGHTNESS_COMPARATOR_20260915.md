# R7 Freire--Vargas 2018 noncompact equilibrium-state tightness comparator

Status: **published primary work and readable author preprint recovered; the
checked theorem gives normalized equilibrium measures on a noncompact state
space but forces tightness rather than an escape law.** This bounded comparison
makes no priority, novelty, exhaustive-search, journal-rank, or
submission-readiness claim. R7 remains `priority_unverified`.

## Why this is a new comparison class

The R7 target is the fixed finite-dimensional Gaussian small-noise family

```text
Pi_(alpha,epsilon)(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x)phi(y) dx dy,
F_alpha(x,y) = exp(-x^2/2)(1+x^2)^alpha y.
```

Its zero fibre is the noncompact line `y=0`; normal coercivity is positive at
finite base points but decays only at infinity. In escaping phases, R7 gives a
normalized marginal after an explicit escape-coordinate change and a
total-variation conclusion for that exact family.

This screen is deliberately outside the already checked compact-minimum,
moving-set, and scalar-Laplace literature. It tests a normalized
equilibrium-state zero-temperature theorem on a countable, noncompact state
space. The source explicitly says its result does not depend on existence of
Gibbs measures. A direct inclusion would have to permit an analogous loss of
tightness or explicitly describe an escaping normalized law; it must also
apply to R7's continuous small-noise geometry rather than only a symbolic
model.

## Recovered source

Ricardo Freire and Victor Vargas, *Equilibrium states and zero temperature
limit on topologically transitive countable Markov shifts*,
**Transactions of the American Mathematical Society** 370(12) (2018),
8451--8465, DOI [10.1090/tran/7291](https://doi.org/10.1090/tran/7291).

The readable author preprint is arXiv:1511.01527v2:

- Primary preprint PDF: <https://arxiv.org/pdf/1511.01527>
- Versioned abstract page: <https://arxiv.org/abs/1511.01527>
- PDF SHA-256: `632af5539ff3f542ce10727f790be35d923630ce842142eb3abc09dcbf57f8e1`
- PDF facts: 17 pages; title and authors shown on p. 1.
- Independently retrieved Crossref record SHA-256:
  `1572ddefde19e746d7436534601ec02d9308a9a4b296f28e46233937c6b1402e`.

The Crossref record gives the published title, authors, journal, volume 370,
issue 12, pp. 8451--8465, and DOI above. The theorem-scope comparison below is
to the recovered arXiv v2 text. It does not infer uninspected differences in
the published version.

## Theorems and mechanism read

| Primary locator | Statement read | R7 comparison |
| --- | --- | --- |
| Preprint pp. 1--3, Theorem 1 | For a topologically transitive countable Markov shift and a summable potential with bounded variation and finite Gurevic pressure, the source gives a unique equilibrium state `mu_(tf)` for every `t>1` and says the family has accumulation points as `t -> infinity`. | This is a family of normalized equilibrium probability measures on a countable-state, noncompact setting. It is a genuine normalized-measure comparator, but the objects are symbolic equilibrium states rather than R7's continuous Gaussian residual posterior. |
| Preprint pp. 4--6, definitions and compact approximation | The source defines summability and notes that summability implies coercivity. It explicitly says the whole shift is not sigma-compact, while it approximates by compact invariant subshifts. | Noncompactness alone is not enough to create R7-type escape. The source uses its summability/coercivity structure to control it. |
| Preprint pp. 7--8, Lemma 1 and (10)--(14) | The source proves that the compact-subshift equilibrium-state sequence is tight. The proof derives a uniform tail bound from coercivity and the summability condition. | This is the opposite of an escape result: the hypotheses are used to prevent mass loss to the countable-state tail. |
| Preprint pp. 12--13, proof of Theorem 1 | The source explicitly concludes that `(mu_(tf))_(t>1)` is tight and then obtains accumulation points as `t -> infinity`. | The checked conclusion supplies no escaped-coordinate law, no non-tight sequence, and no total-variation limit for escaping mass. |

## Direct-inclusion test

| Required R7 feature | What the checked source supplies | Decision |
| --- | --- | --- |
| Normalized measures on a noncompact state space | Yes: equilibrium probability states on a countable Markov shift. | Adjacent context only. |
| Noncompact minimizer/fibre with permitted mass escape | The hypotheses force tightness and compactly localize maximizing measures in the proof. | Not supplied. |
| Finite-dimensional Gaussian small-noise likelihood with a fixed zero fibre | The model is symbolic thermodynamic formalism for a potential `tf`. | Not supplied. |
| Normal direction whose coercivity decays only at infinity | No transverse continuous normal geometry appears in the theorem. | Not supplied. |
| Escape-coordinate limiting law or total-variation conclusion | The theorem supplies existence of accumulation points under tightness. | Not supplied. |

The theorem therefore gives a precise adjacent lesson: a noncompact state space
with normalized equilibrium measures can still have a tight zero-temperature
family when coercivity and summability provide tail control. It neither covers
nor contradicts R7's explicit failure of tightness and escaped-coordinate law.

## Reproduction

```sh
curl -L --fail --silent --show-error \
  'https://arxiv.org/pdf/1511.01527' \
  -o /tmp/r7_freire_vargas_2015.pdf
sha256sum /tmp/r7_freire_vargas_2015.pdf
pdfinfo /tmp/r7_freire_vargas_2015.pdf
pdftotext -layout /tmp/r7_freire_vargas_2015.pdf \
  /tmp/r7_freire_vargas_2015.txt
rg -n -i 'Theorem 1|summable then f coercive|not sigma-compact|tight|proof of theorem 1' \
  /tmp/r7_freire_vargas_2015.txt

curl -L --fail --silent --show-error \
  'https://api.crossref.org/works/10.1090/tran/7291' \
  -o /tmp/r7_freire_vargas_crossref_replay_20260915.json
sha256sum /tmp/r7_freire_vargas_crossref_replay_20260915.json
```

## Boundary

This recovered theorem closes one new source class at the statement actually
read: normalized zero-temperature equilibrium measures on a noncompact
symbolic space under hypotheses that enforce tightness. It does not establish
that no normalized noncompact Gibbs/Laplace theorem with an escaping limit
exists, and it does not alter R7's `priority_unverified` status.

## Manuscript integration replay (2026-09-15)

The independently audited bounded comparison is now included in
`manuscript/r2_beta_phase/log_tail_main.tex`. Its wording calls the objects
equilibrium states, states that coercivity and summability yield tightness,
and restricts the comparison to the absence of R7's continuous Gaussian
fibre/escape-coordinate/TV features.

From `manuscript/r2_beta_phase`, two runs of

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

passed. The log scan for undefined references, warnings, errors, and
overfull/underfull boxes returned no matches; `pdfinfo` reports 12 pages and
`pdffonts` reports every font embedded. This is a bounded source-comparison
replay only and does not establish priority or submission readiness.
