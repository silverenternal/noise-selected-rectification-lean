# R7 Bilodeau--Tang--Stringer 2023 unbounded-latent primary comparator

Status: **one additional primary theorem text recovered and read; it treats a
classical Laplace marginal likelihood on an unbounded positive latent domain,
but its explicit global separation and local nondegeneracy assumptions do not
instantiate the R7 escape family.** This is a bounded theorem-scope
comparison. It makes no claim of search completeness, priority, novelty, or
submission readiness.

## R7 object tested

The object is the fixed Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_section.tex` and its log-power refinement:

```text
Pi_(eta,eps)(dx dy) proportional to
  exp(-F_(eta,c)(x,y)^2/(2 eps^2)) phi(x) phi(y) dx dy,

F_(eta,c)(x,y) = exp(-x^2/2) sqrt(1+x^2)
                  [log(e+x^2)]^eta c(x)y.
```

Its likelihood-zero fibre is the noncompact line `{(x,0): x in R}`. In the
escape phases `eta <= 1`, the exact-family result concerns normalized mass
whose tangential coordinate tends to infinity, followed by a total-variation
limit in a displayed escape coordinate. It is not a theorem about arbitrary
noncompact fibres.

## Recovered primary text and identity

B. Bilodeau, Y. Tang, and A. Stringer, *On the Tightness of the Laplace
Approximation for Statistical Inference*, **Statistics & Probability
Letters** (2023), article 109839, DOI
<https://doi.org/10.1016/j.spl.2023.109839>.

- Public author-version theorem text: arXiv:2210.09442v2,
  <https://arxiv.org/pdf/2210.09442>.
- Recovered PDF: 14 pages, SHA-256
  `025cf2e7853ca5bd702478f6cf8a4111b3c3f3b3d3ec7e33e79f305b6751429e`.
- Version landing-page SHA-256:
  `9d3255119a2e8b6218b2bc111a496dc90e7cc25563414e33b964600f90e8424a`.
  It identifies v2 as 28 March 2023 and gives the stated journal reference
  and related publisher DOI.
- Crossref identity response SHA-256:
  `961c38d814e41c48f222b6fad37bf2ba3d06f71e0a9dfa2de2f50c3b289283f1`.

The accessible 14-page theorem text was read with `pdftotext -layout`.
Checked locators are PDF p. 2, Theorem 2.1 and Corollary 2.2; p. 4,
Proposition 3.6 and Theorem 3.7; p. 5, Assumptions 1--5; and pp. 12--13,
Appendix D.2--D.3.

## Statements actually checked

| Source locator | Hypotheses/conclusion actually read | R7 relevance |
| --- | --- | --- |
| PDF p. 2, equations (2.1)--(2.2), Theorem 2.1; p. 3, Corollary 2.2 | The paper writes a Bayesian evidence or marginal likelihood as an integral over a parameter/latent domain and approximates it by one local Gaussian Laplace factor at `theta_hat_n`. Under Assumptions 1--5 it proves a stochastic relative-error upper bound of order `n^(-1)`. | This is primary evidence that normalizing-constant asymptotics for statistical probability models are established methodology. It is an evidence approximation, not an R7 probability-law limit. |
| PDF p. 4, equation (3.3), Proposition 3.6, Theorem 3.7 | Its Poisson--Gamma random-effects example integrates the latent variable `omega` over `(0,infinity)`. For each fixed `theta>0`, Proposition 3.6 verifies Assumptions 1--5; Theorem 3.7 then gives an explicit lower bound showing the `n^(-1)` relative rate is tight for that marginal-likelihood Laplace approximation. | This is a genuinely unbounded latent integration domain, so it is closer than a purely compact-domain scalar Laplace theorem. The displayed result remains a single-mode local Laplace calculation. |
| PDF p. 5, Assumptions 1--5; pp. 12--13, Appendix D.2 | Assumption 2 requires a uniformly positive local Hessian scale in a fixed ball about `theta^*`. Assumption 3 requires a constant `b>0` such that, on the entire complement of that fixed ball, the log likelihood is lower by at least `n b` asymptotically. In Appendix D.2 the Gamma example sets a fixed finite center `omega_theta^*=lambda^*/theta`, a fixed ball around it, and uses strict convexity of the Bregman divergence to verify the global separation. | These statements impose finite-center localization and rule out a leading contribution which travels along an unbounded zero fibre. |

## Exact scope comparison

| Required R7 feature | Checked primary theorem text | Decision for R7 |
| --- | --- | --- |
| An actually unbounded integration domain | Proposition 3.6 treats `omega in (0,infinity)` in its Gamma random-effect example. | **Supplied in a different, single-mode model.** |
| Noncompact continuum of likelihood minima | Assumptions 2--3 localize around one fixed `theta^*` and impose a strict global log-likelihood gap outside its fixed ball. The Gamma calculation centers at `omega_theta^*`. | **Not supplied.** R7's likelihood rate vanishes on every `(x,0)`. |
| Normal coercivity that deteriorates only at infinity | Assumption 2 has a positive uniform local Hessian lower bound; Appendix D.2 checks it near the fixed finite Gamma mode. | **Not supplied.** The R7 normal Hessian tends to zero along the fibre as `abs(x)->infinity`. |
| Escaping leading mass | Assumption 3 excludes a competing contribution outside the fixed neighborhood by an order-`n` gap. | **Not supplied.** The R7 escape mechanism requires the leading tangential contribution to move outward. |
| Normalized/TV escape-coordinate law | Theorem 2.1 and Theorem 3.7 concern relative error of a scalar evidence/marginal-likelihood Laplace approximation. | **Not supplied.** No escaped-coordinate probability law or total-variation conclusion is stated. |

The unbounded Gamma integration domain does not by itself make the source an
R7 inclusion: its actual theorem hypotheses eliminate the feature that drives
R7, namely mass escaping through a noncompact, flat minimum fibre. This is a
theorem-level comparison to the statements read, not a claim that the paper
has no extension relevant to R7.

## Consequence and reproduction

This source is adverse context against presenting unbounded-domain Laplace
integrals or statistical evidence asymptotics as new by themselves. It does
not cover R7's noncompact zero fibre, tail-degenerate normal coefficient, or
TV escape limit. The appropriate R7 status remains **`priority_unverified`**.

```sh
curl -L --fail --silent --show-error \
  'https://arxiv.org/pdf/2210.09442' \
  -o /tmp/r7_bilodeau_tight_laplace.pdf
sha256sum /tmp/r7_bilodeau_tight_laplace.pdf
pdfinfo /tmp/r7_bilodeau_tight_laplace.pdf
pdftotext -layout /tmp/r7_bilodeau_tight_laplace.pdf - | less
```

The expected PDF SHA-256 is the value recorded above. The comparison requires
the four locator groups listed in the recovery section, rather than metadata
alone.
