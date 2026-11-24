# R7 direct minimum-at-infinity normalized-Laplace primary comparator audit

Status: **two primary theorem texts checked; neither states the R7
minimum-at-infinity normalized result; one foundational normalized-measure
primary source was located but its theorem text was not recoverable from its
publisher endpoint in this audit.** This is a bounded source audit. It makes
no claim about priority, novelty, exhaustive search, or submission readiness.

## Exact comparison object and pass condition

The object is the fixed Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_section.tex` and its log-power refinement:

```text
F_eta(x,y) = exp(-x^2/2) (1+x^2)^(1/2) [log(e+x^2)]^eta y,
Pi_(eta,eps)(dx dy) proportional to
  exp(-F_eta(x,y)^2/(2 eps^2)) phi(x) phi(y) dx dy.
```

Its likelihood minimum set is the noncompact line `{(x,0): x in R}`.  The
normal derivative is nonzero at every finite point, but tends to zero only as
`|x| -> infinity`.  For `eta <= 1`, the asserted exact-family conclusion is
an evidence asymptotic together with a total-variation limit after the
escaping coordinate `H_eta(X^2)/H_eta(T_L)` and the exact normal coordinate
`F_eta(X,Y)/eps`; for `eta > 1`, it is a finite noncompact limiting marginal.

A source counts as a direct inclusion only if a displayed theorem permits all
of the following in one result or an explicit stated corollary:

1. a noncompact minimizer set, or leading mass whose location tends to
   infinity;
2. a normalized small-noise/Laplace probability measure, rather than only an
   unnormalized scalar integral;
3. nonuniform normal coercivity whose degeneration is allowed at infinity;
   and
4. a limiting law for the escaping mass (or an explicitly equivalent
   normalized conclusion).

Matching a scalar logarithm, a generic Laplace expansion, or only a
single-mode posterior law is therefore **not** a pass.

## Theorem-text comparator 1: finite compact minimum set

Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*,
arXiv:2608.02626v1 (2026), is a primary preprint whose versioned text was
recovered and read.

- Versioned abstract: <https://arxiv.org/abs/2608.02626v1>
- Versioned PDF: <https://arxiv.org/pdf/2608.02626v1.pdf>
- PDF SHA-256: `5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`
- Exact locators checked: PDF pp. 5--6, setup and Assumption 2.1; pp. 6--8,
  Assumption 2.3; pp. 21--22, Theorem 3.23; pp. 25--27, Proposition 3.31
  and Example 3.32.

Assumption 2.1 explicitly assumes that `M={f=f_0}` is nonempty and
**compact**, with supplied global integrability and positive exterior
separation. Assumption 2.3 supplies a finite adapted normal-cell
disintegration. Theorem 3.23 assumes pre-existing finite piecewise expansions
`(3.54)` and then makes a finite scalar leading-term assembly. Proposition
3.31 proves a bounded-collar `z^(-1/2) log z` scalar asymptotic.

**Inclusion decision:** fails gates 1--4. In particular, the compactness
hypothesis fails for the R7 zero line before any comparison of constants or
coordinates. The checked theorem is scalar and finite-cell; it contains no
R7-style escaping normalized law. The critical logarithm in Proposition 3.31
is relevant context only, because its collar is bounded and its conclusion is
unnormalized.

This is a comparison to the checked theorem text, not a statement about
possible extensions of the paper.

## Theorem-text comparator 2: normalized single-mode Laplace law

C. Schillings, B. Sprungk, and P. Wacker, *On the convergence of the Laplace
approximation and noise-level-robustness of Laplace-based Monte Carlo methods
for Bayesian inverse problems*, **Numerische Mathematik** 145 (2020),
915--971, DOI <https://doi.org/10.1007/s00211-020-01131-1>, is a published
primary normalized-law comparator.

- Primary text read: <https://link.springer.com/article/10.1007/s00211-020-01131-1>
- Retrieved publisher HTML SHA-256:
  `b04a6122e40eaa773c709366d115f4603e1759e8907d35f474e7d02148898a33`
- Exact locators checked: Section 2.1, Assumption 1 (printed pp. 920--921);
  Section 2.2, Assumption 2, Lemma 1, and Theorem 2 (printed pp. 923--925);
  publisher anchors `#FPar3`, `#FPar5`, `#FPar6`, and `#FPar8`.

The source normalizes
`mu_n(dx)=Z_n^(-1) exp(-n Phi_n(x)) mu_0(dx)` and approximates it by one
Gaussian. Assumption 1 requires a **unique** minimizer `x_n` of the effective
rate and a positive-definite Hessian there. Assumption 2 further requires a
positive-definite limiting Hessian, uniform off-ball lower bounds, derivative
control, and an integrable envelope. Theorem 2 concludes
`d_H(mu_n,L_(mu_n))=O(n^(-1/2))`.

**Inclusion decision:** the source passes gate 2, so normalized probability
Laplace conclusions are established methodology. It fails gates 1, 3, and 4
for R7: R7 has a continuum of minimizers, a flat tangent direction, normal
coercivity tending to zero at infinity, and an escaping rescaled law. The
unique-minimizer and positive-definite-Hessian hypotheses already prevent
instantiation of the checked theorem.

This is theorem-level non-inclusion only. A Hellinger conclusion in an
applicable one-mode setting does not yield the stated R7 theorem after its
hypotheses fail.

## Located but text-unrecovered foundational normalized-measure source

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of Probability
Measures*, **Annals of Probability** 8(6) (1980), DOI
<https://doi.org/10.1214/aop/1176994579>, is a direct bibliographic candidate
because its title concerns normalized probability measures.

- Publisher PDF locator advertised by OpenAlex:
  <https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.pdf>
- Crossref primary-download locator:
  <http://projecteuclid.org/download/pdf_1/euclid.aop/1176994579>
- OpenAlex metadata response SHA-256:
  `5f72adcb80b999851931d41d0a5724d7a1351de678d4061db22d426e5297e606`
- Crossref metadata response SHA-256:
  `eeb6c5adf8edc3a70281547efaa6e42def171bec7e5aabae85a8e4b1583df7dc`

On 2026-09-14 both advertised PDF locators returned HTML access pages in this
environment rather than PDF bytes. Their returned-body SHA-256 values were
`d61dcd9ed87ae2ab5d2d90e1f36b26d5c2a0a84ae195bd57885b0837d8c7820d` and
`4ff4e8f8689701d414a980ed31bb23bb86116787bf3d4630c134b66ac9be2749`.
No theorem, hypothesis, page, or conclusion from Hwang is relied on here.
It remains a source-recovery obligation, not evidence for either inclusion or
non-inclusion.

## Bounded discovery and disposition

Three metadata queries were retained for this targeted screen:

| query family | retained response SHA-256 | result used here |
| --- | --- | --- |
| OpenAlex, quoted `Laplace's method revisited` | `5f72adcb80b999851931d41d0a5724d7a1351de678d4061db22d426e5297e606` | Identified Hwang and its publisher PDF locator. |
| OpenAlex, `Laplace asymptotics noncompact minima` | `9651baa3ef5788b373c295f97391fa538ac1ba4806e3267911b79e94004d5344` | No candidate with recovered direct theorem text. |
| Crossref, `Laplace asymptotics noncompact minimum infinity` | `40297b856cc4982cbd871e5f88b7646d2e7968607a136784f00623054be545ff` | Lexical results were dominated by transforms and infinity-Laplace PDEs. |

The checked Ievlev and Schillings--Sprungk--Wacker statements do not include
the exact R7 result, for explicit compactness and unique-nondegenerate-mode
reasons. The screen does not establish that a direct minimum-at-infinity
theorem is absent. Hwang must be read before it can be placed on either side
of this comparison. The appropriate R7 research status remains
**`priority_unverified`**.

## Audit boundary

This artifact does not alter the manuscript, a controlling ledger, or any
existing comparator record. It supplements the narrower existing screens:
`R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md`,
`R7_MINIMUM_AT_INFINITY_PRIMARY_SCREEN_20260914.md`, and
`R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md`.
