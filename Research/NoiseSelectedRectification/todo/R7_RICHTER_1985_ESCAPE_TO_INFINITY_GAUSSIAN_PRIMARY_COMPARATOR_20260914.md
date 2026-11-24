# R7 Richter 1985 Gaussian escape-to-infinity primary comparator

Status: **primary theorem text recovered and read; theorem-level
non-inclusion checked; R7 priority remains `priority_unverified`.** This is a
bounded comparison with one readable original article. It neither reports an
exhaustive search nor licenses a claim of firstness, originality, Q2 status,
or submission readiness.

## R7 statement tested

The comparison target is the explicit family in
`manuscript/r2_beta_phase/log_tail_main.tex` and
`manuscript/r2_beta_phase/log_tail_section.tex`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Pi_epsilon(dx dy) proportional to
  exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x)phi(y) dx dy.
```

The likelihood-rate zero set is the fixed, noncompact regular line
`{(x,0): x in R}`.  At finite `x`, the normal coefficient is nonzero, while
`a_alpha(x)` tends to zero as `abs(x)` tends to infinity.  The stated exact
family result has a three-regime evidence classification and, in the
nonintegrable regimes, a normalized escaping marginal, with a critical
`epsilon log log(1/epsilon)` scale and a total-variation limit in a logarithmic
escape coordinate.  It is not a theorem about arbitrary noncompact fibres.

## Recovered primary article and checked text

W.-D. Richter, *Laplace-Gauss Integrals, Gaussian Measure Asymptotic
Behaviour and Probabilities of Moderate Deviations*, **Zeitschrift fuer
Analysis und ihre Anwendungen** 4(3) (1985), 257--267, DOI
[10.4171/zaa/151](https://doi.org/10.4171/zaa/151), was retrieved from the
publisher PDF:

<http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8>

The recovered PDF is 11 pages, has SHA-256
`8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`, and was
read through `pdftotext -layout` at
`/tmp/r7_richter_1985.txt`. The English abstract says explicitly that the
paper derives Gaussian-measure asymptotics for Borel sets whose distance from
the origin tends to infinity. The following assertions were read in the
printed primary text.

| Locator | Checked statement | Relevance and limit |
| --- | --- | --- |
| pp. 257--259, definition (1), Lemma 1 and Theorem 1 | For a Borel set `A` in finite-dimensional Euclidean space, the paper defines the Laplace-Gauss integral `I(lambda) = integral_{lambda A} exp(-|x|^2/2) dx`. Theorem 1 gives an exact radial/spherical representation of `I(lambda)` through the spherical fraction of `A` at each radius. | This is a scalar Gaussian-measure identity for a *set* and radial geometry. It has neither an epsilon-dependent likelihood factor nor a normalized posterior. |
| pp. 260--261, Corollary 1 | For a family `A(lambda)` whose radial fraction is identically one and whose closest radius `a(lambda)` is bounded below by a positive constant, the displayed asymptotic is of the form `I(lambda) ~ constant * lambda^(k-2) exp(-lambda^2 a(lambda)/2)`. | This confirms that Gaussian mass in moving distant regions and its exponential scale are established objects. It does not classify a fixed noncompact minimizer fibre with a vanishing transverse coefficient. |
| pp. 262--264, Section 3, Lemmas 2--6 | Section 3 is expressly about Borel sets whose distance from the origin tends to infinity. Lemma 2 gives the standard Gaussian exterior-ball tail. Lemma 3 treats thin moving shells. Lemmas 4--6 give particular moving sets and orthant/ellipsoid tail formulas. | The escaping object is a prescribed moving event/set under one Gaussian law. These displayed results contain no likelihood-rate zero set, no normal-fibre degeneration, and no limit of a family of normalized measures. |
| pp. 265--266, Theorems 2--3 | The final theorems apply the preceding set-probability estimates to moderate deviations of sums of iid vectors, with uniform scalar probability approximations under displayed tail assumptions. | These are moderate-deviation probability theorems, not small-noise evidence identities or total-variation escape laws. |

## Hypothesis-by-conclusion test

| R7 material feature | Richter theorem pages | Result of test |
| --- | --- | --- |
| A fixed noncompact zero fibre of a likelihood rate | The source begins from a Borel set `A` (or a moving family `A(lambda)`) and the quadratic Gaussian exponent. No checked result assumes a zero set of an additional likelihood. | **Not supplied.** The source's escape geometry is a moving event, rather than R7's fixed line `y=0`. |
| Normal coercivity positive at finite base points and tending to zero only along the fibre at infinity | The checked radial representation and set-tail lemmas use the fixed isotropic Gaussian quadratic form. | **Not supplied.** No transverse coefficient comparable to `a_alpha(x)` occurs in the displayed statements. |
| A three-regime tail-exponent transition and `epsilon log log(1/epsilon)` evidence normalizer | The displayed asymptotics are Gaussian moving-set tails and moderate-deviation estimates. | **Not supplied.** No R7 `alpha` family or critical logarithmic-coordinate normalization was read. |
| Normalized probability law with outward escaping mass | Theorems 1--3 give scalar integrals/probabilities. | **Not supplied.** The source has no checked posterior/marginal rescaling theorem. |
| Total-variation convergence in an escape coordinate and two-sided tail weights | No such conclusion appears in the checked theorem pages. | **Not supplied.** |

The source is therefore adverse context against presenting Gaussian escape to
infinity or scalar tail asymptotics as novel by themselves. Its theorem
objects and hypotheses do not instantiate the R7 family, and its scalar
conclusions do not imply the R7 escaping marginal or total-variation result.
This is an explicit non-inclusion only for the statements read.

## Reproduction

```sh
curl -L --fail --silent --show-error \
  'http://www.ems-ph.org/journals/show_pdf.php?issn=0232-2064&vol=4&iss=3&rank=8' \
  -o /tmp/r7_richter_1985.pdf
sha256sum /tmp/r7_richter_1985.pdf
pdfinfo /tmp/r7_richter_1985.pdf
pdftotext -layout /tmp/r7_richter_1985.pdf /tmp/r7_richter_1985.txt
```

## Remaining boundary and route decision

This recovery narrows one direct adjacent class: moving Gaussian sets with
distance tending to infinity. It does **not** resolve the decisive source
question: whether a readable primary theorem already treats a normalized
small-noise measure having a fixed noncompact manifold of minima, normal
coercivity that degenerates only at infinity, and an explicitly rescaled
escaping total-variation law. The known checked sources do not establish
that no such theorem exists. R7 must consequently remain
**`priority_unverified`**. The next source screen must target that joint
hypothesis/conclusion combination rather than generic Gaussian tails,
large deviations, or scalar Laplace asymptotics.

## Manuscript integration replay

The bounded comparison is now stated in
`manuscript/r2_beta_phase/log_tail_main.tex`, with the article's standard
bibliographic entry. The manuscript says only that the checked moving-set
theorems do not contain the fixed noncompact likelihood fibre,
tail-degenerate transverse coefficient, phase transition, or
escape-coordinate total-variation conclusion. It preserves the explicit
priority boundary.

From `manuscript/r2_beta_phase`, the following completed on 2026-09-14:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
pdfinfo log_tail_main.pdf
pdffonts log_tail_main.pdf
```

The diagnostic scan had no matches; `pdfinfo` reports 11 pages and every
listed PDF font is embedded. This is a source-comparison integration replay,
not a priority or submission-readiness decision.
