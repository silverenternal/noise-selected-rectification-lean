# R7 Fatalov 2017 compact-minimum-manifold primary comparator

Status: **primary theorem text recovered and read; theorem-level
non-inclusion checked.** This is a bounded comparison against one original
article. It makes no priority, novelty, exhaustive-search, journal-rank, or
submission-readiness claim.

## Exact R7 object and test

The comparison target is the fixed Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_main.tex` and
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Pi_(alpha,epsilon)(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x)phi(y) dx dy.
```

Its rate-zero set is the fixed noncompact line `{(x,0): x in R}`.  The
normal coefficient is nonzero at every finite base point but tends to zero as
`abs(x)` tends to infinity.  In its escaping phases, the exact-family result
is an evidence asymptotic together with a normalized marginal law after a
specified escape-coordinate change (and total-variation convergence there).

A source is a direct inclusion only when a displayed theorem, or a stated
corollary of it, jointly permits: a noncompact minimizing set or leading mass
escaping to infinity; a normalized small-noise/Laplace probability measure;
normal coercivity allowed to degenerate only at infinity; and a limiting law
for that escaping mass. A scalar asymptotic alone does not pass this test.

## Recovered primary text

V. R. Fatalov, *Exact Laplace-type asymptotic formulas for the Bogoliubov
Gaussian measure: The set of minimum points of the action functional*,
**Teoreticheskaya i Matematicheskaya Fizika** 191(3) (2017), 456--472,
DOI [10.4213/tmf9171](https://doi.org/10.4213/tmf9171), with English
translation in *Theoretical and Mathematical Physics* 191(3), 870--885,
DOI [10.1134/S0040577917060071](https://doi.org/10.1134/S0040577917060071),
was recovered from the original Math-Net PDF endpoint.

- Math-Net record: <https://www.mathnet.ru/eng/tmf9171>
- Retrieved PDF endpoint:
  <https://www.mathnet.ru/php/getFT.phtml?jrnid=tmf&paperid=9171&what=fullt&option_lang=eng>
- Recovered PDF SHA-256:
  `5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`
- PDF facts: 17 pages; printed Russian pp. 456--472.
- Extracted layout text SHA-256:
  `a09fb66e04de64642f175d9b34c29fe9e02d63cc95303a772e44bc7a3d101363`.

The article's English Math-Net record says that it proves exact large-deviation
asymptotics for the Bogoliubov measure in an `L^p` norm, using a Laplace method
for Gaussian measures in function spaces. The source text itself was read at
the locators below; the comparison does not rely on title or abstract alone.

| Primary locator | Statement read | R7 consequence |
| --- | --- | --- |
| Printed pp. 456--460, Theorem 1, formulas (1.15)--(1.17) | For selected `p`, the source states a scalar large-deviation tail probability asymptotic `P{integral_0^beta |xi(t)|^p dt > u^p} = c_1 exp(-C u^2)(1+o(1))` as `u -> infinity`. | This is a scalar probability asymptotic. It does not state a family of normalized tilted measures, an escape-coordinate law, or total-variation convergence. |
| Printed pp. 463--465, Conditions B.1--B.5 and Theorem 3, formula (3.5) | The abstract Gaussian theorem takes a centered Gaussian measure in a Hilbert space and requires the rate quadratic form to attain its minimum on a one-dimensional twice-differentiable **compact** manifold `M` on `partial D`. It concludes the scalar asymptotic `P_A(uD) = exp(-u^2/(2 sigma^2)) (1/(2 pi)) integral_M c(x)dV_M(x)(1+o(1))`. | The compact-minimum premise fails for the R7 line. The conclusion remains an unnormalized tail probability rather than the required normalized escape law. |
| Printed pp. 466--468, formulas (4.10)--(4.14), Lemmas 5--6 | In the article's application, the minimizer set is explicitly a closed compact curve `M_0` together with its negative; Lemma 5 calls `M=M_0 union (-M_0)` a compact one-dimensional manifold. | This instantiation is compact and is subject to B.3's pointwise strict normal nondegeneracy condition on that compact `M`. It does not allow R7's transverse coefficient to decay along an unbounded zero fibre. |

## Feature-by-feature decision

| Required R7 feature | Checked Fatalov 2017 theorem text | Decision |
| --- | --- | --- |
| Fixed noncompact minimum/zero fibre | Condition B.2 requires a compact manifold; the application makes this explicit in Lemma 5. | Not supplied. |
| Coercivity positive at finite points but allowed to vanish only at infinity | B.3 imposes strict nondegeneracy in normal complements for every point of the compact `M`. | Not supplied. |
| Normalized small-noise probability measure | Theorem 3 and Theorem 1 give scalar probabilities/asymptotics. | Not supplied. |
| Escape-coordinate limiting law | No checked theorem statement contains an escaping coordinate or a law for a normalized location variable. | Not supplied. |
| Total-variation convergence and two-tail mass weights | No checked theorem statement has a total-variation conclusion. | Not supplied. |

Fatalov 2017 is close context for Gaussian Laplace asymptotics around a
manifold of minimizing points. Its displayed compactness and scalar-conclusion
boundaries mean that the checked statements do not instantiate the exact R7
family. This is not an assertion that other results of the author, or an
unread extension of this result, cannot bear on R7.

## Reproduction

```sh
curl -L --fail --silent --show-error -A 'Mozilla/5.0' \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=tmf&paperid=9171&what=fullt&option_lang=eng' \
  -o /tmp/r7_fatalov_2017_mathnet_eng.pdf
file /tmp/r7_fatalov_2017_mathnet_eng.pdf
sha256sum /tmp/r7_fatalov_2017_mathnet_eng.pdf
pdfinfo /tmp/r7_fatalov_2017_mathnet_eng.pdf
pdftotext -layout /tmp/r7_fatalov_2017_mathnet_eng.pdf \
  /tmp/r7_fatalov_2017_mathnet_eng.txt
rg -n 'Теорема 1|Условие B.2|Теорема 3|компактном многообразии|Лемма 5' \
  /tmp/r7_fatalov_2017_mathnet_eng.txt
```

## Boundary

This recovered source removes one readable compact-manifold Gaussian
large-deviation candidate from the direct-inclusion set at the theorem text
actually checked. It does not establish absence of a theorem with R7's full
joint structure. R7 therefore remains `priority_unverified`.

## Manuscript integration replay (2026-09-15)

After the separate independent audit repaired the B.3 description, the
bounded comparison was added to `manuscript/r2_beta_phase/log_tail_main.tex`.
The text says only that the compact one-dimensional minimizer premise and
scalar tail-probability conclusion do not directly instantiate R7; it makes
no priority claim. The standard translated-journal bibliographic entry is
used for the citation while the source record above identifies the recovered
PDF as the Russian original.

From `manuscript/r2_beta_phase`, two runs of

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

completed successfully. The diagnostic scan

```sh
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
```

had no matches. `pdfinfo` reports 12 pages and `pdffonts` reports every
listed font embedded. This validates the bounded comparison's manuscript
integration only; R7 remains `priority_unverified`.
