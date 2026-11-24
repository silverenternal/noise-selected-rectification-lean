# R7 bounded normal-coefficient stability: theorem-level comparator screen

Status: **two primary theorem texts checked; neither includes the stated
atom; priority remains unverified.** This is a finite source screen, not an
exhaustive literature search. It supplies neither a firstness claim nor a
general stability theorem.

## Exact atom tested

The object is the proposition in
`manuscript/r2_beta_phase/log_tail_bounded_coefficient_stability_extension.tex`.
For a fixed `alpha > 1/2` and fixed Borel function

```text
0 < c_- <= c(x) <= c_+ < infinity,
F_(alpha,c)(x,y) = exp(-x^2/2) (1+x^2)^alpha c(x)y,
```

the proposition proves the exact evidence constant and a transformed joint
total-variation limit:

```text
Z^c_alpha(epsilon)/epsilon -> B_(alpha,c)/sqrt(2*pi),
B_(alpha,c) = integral_R (1+x^2)^(-alpha)/c(x) dx,
(X, F_(alpha,c)(X,Y)/epsilon)
  ->_TV q_(alpha,c)(x) dx tensor N(0,1),
q_(alpha,c)(x) = (1+x^2)^(-alpha)/(c(x) B_(alpha,c)).
```

The coefficient is allowed to be discontinuous and to vary arbitrarily on
bounded sets. It is *not* a moving `epsilon`-dependent coefficient. The zero
fibre is the noncompact line `{(x,0): x in R}`; at every finite base point the
normal derivative is nonzero, but its unperturbed magnitude tends to zero at
infinity.

## Primary text 1: finite normal-cell Laplace method

Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*,
arXiv:2608.02626v1 (2026), is a recovered primary preprint. The versioned PDF
is available at <https://arxiv.org/pdf/2608.02626v1.pdf>; its SHA-256 is
`5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`.
The local copy and page extracts are retained at
`/tmp/ievlev_primary_20260914_v2/`. Recovery details are in
`G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`.

The checked statements are PDF pp. 5--8, Assumptions 2.1 and 2.3, and pp.
21--22, Theorem 3.23:

* the minimum set `M={f=f_0}` is assumed nonempty and **compact**;
* Assumption 2.3 assumes a finite Borel refinement with supplied adapted
  normal cells and a supplied a.e.-disjoint change of variables; and
* Theorem 3.23 only assembles a finite collection of already supplied
  piecewise scalar expansions `(3.54)` into an unnormalised scalar leading
  term.

This is pertinent primary context for fibrewise normal coordinates and for
coefficients/Jacobians varying over a base. It does not give an arbitrary
measurable normal coefficient theorem: its finite-cell local data are inputs
on a compact base.

## Primary text 2: normalized Laplace approximation

C. Schillings, B. Sprungk, and P. Wacker, *On the convergence of the Laplace
approximation and noise-level-robustness of Laplace-based Monte Carlo methods
for Bayesian inverse problems*, **Numerische Mathematik** 145 (2020),
915--971, DOI <https://doi.org/10.1007/s00211-020-01131-1>, is a recovered
published primary comparator. The retrieved publisher HTML has SHA-256
`b04a6122e40eaa773c709366d115f4603e1759e8907d35f474e7d02148898a33`.
Recovery and page locators are recorded in
`R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md`.

The checked text is Section 2.1, Assumption 1 (printed pp. 920--921), and
Section 2.2, Assumption 2, Lemma 1, and Theorem 2 (pp. 923--925). It studies
normalized posteriors `mu_n` and a single Gaussian Laplace approximation.
Assumption 1 requires a unique minimizer of the effective rate and a positive
definite Hessian there. Assumption 2 adds a positive-definite limiting Hessian,
off-ball lower bounds, derivative control, and an integrable global envelope.
Theorem 2 proves a Hellinger estimate

```text
d_H(mu_n, L_(mu_n)) = O(n^(-1/2)).
```

Thus a normalized probability-law Laplace conclusion, including a
parameter-dependent sequence of rates, is established methodology. The
checked theorem does not state a normal-coordinate pushforward, an exact
evidence constant, or a joint total-variation limit.

## Feature comparison

| Atom feature | Ievlev v1 checked text | Schillings--Sprungk--Wacker checked text | decision for the stated atom |
| --- | --- | --- | --- |
| Noncompact regular zero fibre | Compact `M` is an explicit global hypothesis. | A unique minimizer is an explicit hypothesis. | Both hypotheses fail for `{y=0}`. Neither theorem proves this atom. |
| Base-varying normal data | Finite supplied normal cells and their Jacobians may vary over finite compact-base pieces. | A varying sequence of effective rates is allowed under mode-local uniform hypotheses. | Related methodology only; neither supplies a Borel `c(x)` normal multiplier on an unbounded fibre. |
| Borel bounded positive coefficient | Checked local cells/maps are regular geometric data; no theorem was read with arbitrary Borel `c`. | Smooth derivative and Hessian hypotheses are explicit. | Not supplied. The present atom's measurability-only coefficient is outside the read hypotheses. |
| Exact constant `B_(alpha,c)/sqrt(2*pi)` | Theorem 3.23 assembles supplied scalar constants for a finite compact decomposition. | Theorem 2 is a probability-distance bound, not an evidence asymptotic. | Not supplied. |
| Fibrewise rescaling `F_(alpha,c)/epsilon` | Supplied normal coordinates occur locally, but the checked global result is scalar and finite. | The approximant is one Gaussian around one mode. | Not supplied. |
| Joint TV product limit | No checked global normalized-TV theorem. | Hellinger convergence to a one-mode Gaussian, not the displayed joint pushforward. | Not supplied. A metric implication in an applicable setting cannot repair the failed hypotheses. |

The compactness/unique-minimizer failures each give theorem-level
non-inclusion of this exact atom in the corresponding *checked theorem*.
They do not rule out other theorems or extensions.

## Discovery boundary

The repository's 2026-09-14 candidate searches for noncompact,
minimum-at-infinity, and unbounded-domain Laplace terms are documented in
`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`, section "Bounded
comparator-discovery replay". The OpenAlex queries received anonymous
rate-limit responses and the Crossref queries failed before a response body;
they recovered no candidate theorem text. This only records the scope of the
search attempt. It is not evidence that a direct Borel-coefficient,
noncompact-fibre, or joint-TV theorem does not exist.

## Disposition

The exact fixed-coefficient proof remains a valid conventional atom as
independently checked in `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_AUDIT_20260914.md`.
The present source record shows that its ingredients are adjacent to known
finite normal-cell and normalized-law Laplace methods, while the two checked
theorems do not contain its stated package. The correct research and release
status remains **`priority_unverified`**. No assertion of novelty, firstness,
general perturbation stability, or submission readiness follows from this
screen.
