# Independent audit: R7 Fatalov 2017 manuscript integration

Status: **current integration and bibliography replay pass.** This is an
independent audit of the Fatalov 2017 paragraph presently in
`manuscript/r2_beta_phase/log_tail_main.tex` and its bibliographic entry. It
does not establish priority, novelty, exhaustive coverage, journal rank, or
submission readiness. R7 remains `priority_unverified`.

## Fresh source recovery

This audit independently retrieved the Math-Net PDF with a distinct user-agent:

```sh
curl -L --fail --silent --show-error \
  -A 'Mozilla/5.0 (post-integration independent audit)' \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=tmf&paperid=9171&what=fullt&option_lang=eng' \
  -o /tmp/r7_fatalov_2017_postintegration_20260915.pdf
sha256sum /tmp/r7_fatalov_2017_postintegration_20260915.pdf
pdfinfo /tmp/r7_fatalov_2017_postintegration_20260915.pdf
pdftotext -layout /tmp/r7_fatalov_2017_postintegration_20260915.pdf \
  /tmp/r7_fatalov_2017_postintegration_20260915.txt
```

The response is the 17-page Russian original, with SHA-256
`5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`.
The `option_lang=eng` endpoint parameter does not make this recovered PDF an
English translation. The source claims below are checked against the original
printed text.

The bibliography entry was separately verified through:

```sh
curl -L --fail --silent --show-error \
  -A 'Mozilla/5.0 (post-integration independent audit)' \
  'https://api.crossref.org/works/10.1134/S0040577917060071' \
  -o /tmp/r7_fatalov_2017_postintegration_crossref_20260915.json
sha256sum /tmp/r7_fatalov_2017_postintegration_crossref_20260915.json
```

The Crossref response SHA-256 is
`a3744d2b4bea448ab4b6c7678dd88f32abb868d77c2463aed52880dbd9e543c2`.
It lists V. R. Fatalov, the exact English title, *Theoretical and Mathematical
Physics* 191(3), 870--885 (2017), and DOI `10.1134/S0040577917060071`.
These agree with the entry at `log_tail_main.tex:244`.

## Scope audit

The current paragraph at `log_tail_main.tex:151`--`:157` is tested below
against the independently extracted source.

| Manuscript statement | Primary locator | Audit result |
| --- | --- | --- |
| The minimizer set is a compact one-dimensional twice-differentiable manifold. | Printed pp. 463--464, Condition B.2: the quadratic form attains its minimum on a one-dimensional twice-differentiable `компактном многообразии M`. Printed pp. 466--467, Lemma 5, realizes a compact one-dimensional manifold in the application. | Accurate. |
| The theorem gives a scalar tail-probability asymptotic. | Printed pp. 459--460, Theorem 1, (1.15), and pp. 464--465, Theorem 3, (3.5), both display scalar probabilities with asymptotic factors. | Accurate. |
| The checked theorem does not admit R7's noncompact zero line. | Compactness is an explicit B.2 premise, whereas R7's stated zero fibre is the noncompact line `y=0`. | Accurate as a direct-instantiation comparison. |
| The checked theorem does not state a normalized escape-coordinate law or total-variation convergence. | The source outcomes used in the paragraph are Theorems 1 and 3, both scalar probability asymptotics; no escape coordinate or total-variation statement is in either displayed conclusion. | Accurate at the checked-theorem scope. |
| Priority remains unresolved. | The paragraph says "leaves priority unresolved" and does not use `first`, `novel`, `original`, `Q2`, `submission-ready`, or equivalent priority language. | Accurate and appropriately bounded. |

No claim in the integrated paragraph requires the stronger, unproved assertion
that all Fatalov results fail to cover R7. Its wording is limited to the
checked theorem.

## Isolated manuscript replay

An isolated temporary directory received the current main file and all its
local `*.tex` inputs. Two passes completed successfully:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

The diagnostic scan had no matches. The isolated PDF has SHA-256
`94f1e92532f2069cb5d2db1e6ade6db8858459ddc99518bffe8db3aa219e6370`,
title *Escape Classifications for a Noncompact Gaussian Small-Noise Family*,
12 pages, and embedded fonts. Its `.aux` file resolves `Fatalov2017` to
bibliography item 12.

## Disposition

The current Fatalov 2017 manuscript paragraph and bibliography faithfully
state the compact-manifold/scalar-probability boundary found in the recovered
primary text. The integration supplies no priority conclusion.
