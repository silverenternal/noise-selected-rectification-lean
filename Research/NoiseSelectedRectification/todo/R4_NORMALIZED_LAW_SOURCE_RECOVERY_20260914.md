# R4 normalized-law primary-source recovery

Status: **two relevant primary theorem texts recovered and read; priority
remains unverified.** This note closes neither the priority gate nor the
coalescing candidate. It records theorem-level comparison only where source
text was actually available on 2026-09-14.

## Candidate tested

For positive integers `m,n`, the R4 candidate uses the normalized laws from

```text
rho(x) exp(-x^(2m) (x-tau)^(2n) / (2 eps^2)) dx,
tau = eps^(1/(m+n)) lambda.
```

The feature relevant here is T2: compact-`lambda` uniform total-variation
convergence of the rescaled, normalized physical laws to a generally
non-Gaussian two-contact profile.  T2 is not a claim about a one-point
quadratic Laplace approximation.

## Schillings--Sprungk--Wacker (2020): recovered and read

* C. Schillings, B. Sprungk, P. Wacker, *On the convergence of the Laplace
  approximation and noise-level-robustness of Laplace-based Monte Carlo
  methods for Bayesian inverse problems*, **Numerische Mathematik** 145
  (2020), 915--971, DOI `10.1007/s00211-020-01131-1`.
* Primary full-text URL read:
  `https://link.springer.com/article/10.1007/s00211-020-01131-1`.
  The retrieved publisher HTML is CC-BY according to its embedded article
  metadata; SHA-256 is
  `b04a6122e40eaa773c709366d115f4603e1759e8907d35f474e7d02148898a33`.
* Exact HTML locators: Section 2.1, **Assumption 1** (publisher printed
  pp. 920--921); Section 2.2, **Assumption 2**, Lemma 1 and **Theorem 2**
  (pp. 923--925).  The web anchors are `#FPar3`, `#FPar5`, `#FPar6`, and
  `#FPar8` respectively.

The source defines posteriors of the form

```text
mu_n(dx) = Z_n^(-1) exp(-n Phi_n(x)) mu_0(dx)
```

and its Laplace approximation is the single Gaussian
`N(x_n, n^(-1) C_n)`.  Assumption 1 explicitly requires that the effective
rate `I_n` have a **unique** minimizer `x_n` and that
`nabla^2 I_n(x_n)` be positive definite.  Assumption 2 further requires a
positive-definite limiting Hessian, uniform off-ball energy lower bounds,
uniform third-derivative control, and an integrable global envelope.  Under
these hypotheses Theorem 2 proves

```text
d_H(mu_n, L_{mu_n}) = O(n^(-1/2)).
```

The section defines both total variation and Hellinger distance; its displayed
main theorem has the Hellinger conclusion above.  Thus this is direct primary
evidence that normalized-law convergence to a Laplace approximation is
established methodology.  Standard metric inequalities can convert an
applicable Hellinger bound into qualitative TV control, but that does not
alter the hypotheses or make this theorem a proof of R4-T2.

### Feature-by-feature decision

| Feature | Text actually checked | Decision |
| --- | --- | --- |
| Normalized posterior law and probability-law distance | Yes: normalized `mu_n`; Theorem 2 gives Hellinger convergence to its Gaussian Laplace approximation | This conclusion type is prior art under its hypotheses. |
| Two separated contacts at `tau > 0` | Assumption 1 requires one unique minimizer | R4 has two zero-energy minimizers `0,tau`; theorem is inapplicable. |
| Coalesced contact at `tau = 0` | Assumption 1 requires positive-definite Hessian | The R4 rate has order `2(m+n)` at zero, so its Hessian is zero; theorem is inapplicable. |
| Permanently degenerate contacts | Positive-definite Hessian is explicit | Not covered. |
| Uniform crossover in `lambda` | The checked theorem treats a sequence `n -> infinity`, with no coalescing parameter | Not covered. |
| Non-Gaussian scaled profile and its TV limit | The approximant is a single Gaussian `N(x_n,n^(-1)C_n)` | Not covered. |

The two failures of the source hypotheses are sufficient to prevent direct
subsumption of R4-T2.  They are **not** evidence that T2 is new: the theorem
establishes an important normalized-law comparator, while the remaining
degenerate/multi-minimum literature search is still required.

## Helin--Kretschmann (2022): primary theorem text recovered

* T. Helin, R. Kretschmann, *Non-asymptotic error estimates for the Laplace
  approximation in Bayesian inverse problems*, **Numerische Mathematik** 150
  (2022), 521--549, DOI `10.1007/s00211-021-01266-9`, preprint
  `arXiv:2012.06603`.
* Crossref provides publisher full-text endpoints
  `https://link.springer.com/content/pdf/10.1007/s00211-021-01266-9.pdf` and
  `https://link.springer.com/article/10.1007/s00211-021-01266-9/fulltext.html`.
  OpenAlex independently identifies the publisher version as CC-BY and the
  Würzburg repository record `https://opus.bibliothek.uni-wuerzburg.de/frontdoor/index/index/docId/26539`.

Before the later archived recovery, the following direct retrieval attempts
failed in this environment: the Springer PDF returned TLS
`bad record mac` / HTTP2 framing failures; the Springer article/full-text
endpoints returned the same connection failures; `arxiv.org`,
`export.arxiv.org`, `ar5iv`, and arXiv Vanity reset the connection; and the
Würzburg repository presented an Anubis JavaScript challenge.  Metadata and
abstract text are therefore deliberately not used to infer its hypotheses,
metric, rate, or whether it treats degeneracy or multiple minimizers.

`R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md` now records an archived
arXiv PDF, its SHA-256, Assumptions 3.1--3.3, Theorem 3.4, and the
parameterized Theorem 5.3. The unique global minimizer and positive-definite
Hessian hypotheses fail for R4's two positive-separation zeroes and fused
contact. This is a checked non-inclusion for that theorem, not a priority
conclusion.

## Resulting gate

The recovery changes the R4 source position in two limited ways:

1. A normalized-law/Hellinger Laplace result is now primary-text verified and
   cannot be presented as a novel conclusion type.
2. The coalescing, multiple-minimum and degenerate portions of R4-T2 are not
   included in the checked SSW or Helin--Kretschmann theorems because their
   explicit unique, nondegenerate-minimum assumptions fail.

The priority status remains `priority_unverified`. Before any firstness or
submission-ready assertion, recover primary theorem text for uniform
**degenerate** multiple-minimum Laplace/posterior laws and compare each source
against the full T1--T3 package rather than against T2 alone.
