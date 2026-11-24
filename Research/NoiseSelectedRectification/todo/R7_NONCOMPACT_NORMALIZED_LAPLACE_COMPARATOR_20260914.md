# R7 noncompact normalized-Laplace comparator audit

Status: **one primary normalized-law theorem read; checked non-inclusion; priority remains unverified.** This record compares one actual primary theorem to the exact R7 family. It is not an assertion that R7 is first, nor a general theorem for noncompact fibres.

## Exact target

The target is only the Gaussian logarithmic-tail family proved at scalar level in `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Pi_epsilon(dx dy) proportional to exp(-F_alpha(x,y)^2/(2 epsilon^2)) phi(x)phi(y) dx dy.
```

For every finite `x`, the zero set contains `(x,0)` and the normal derivative is `a_alpha(x)`, which is nonzero. The full minimizer set of the likelihood rate `Phi_alpha = F_alpha^2/2` is therefore the noncompact line `{(x,0): x in R}`, rather than a unique point. Its normal Hessian is `a_alpha(x)^2`, tending to zero as `|x|` tends to infinity. The completed exact-family calculation concerns evidence and marginal-TV limits, including the critical logarithmic escape coordinate. It does not claim an ordinary single-mode Gaussian Laplace approximation.

## Recovered primary theorem

C. Schillings, B. Sprungk and P. Wacker, *On the convergence of the Laplace approximation and noise-level-robustness of Laplace-based Monte Carlo methods for Bayesian inverse problems*, **Numerische Mathematik** 145 (2020), 915--971, DOI [10.1007/s00211-020-01131-1](https://doi.org/10.1007/s00211-020-01131-1), is a primary published comparator for normalized Laplace laws. Its publisher HTML was recovered and read, with SHA-256 `b04a6122e40eaa773c709366d115f4603e1759e8907d35f474e7d02148898a33`; the reproducible source and printed locators are preserved in `R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md`, Section "Schillings--Sprungk--Wacker (2020): recovered and read."

The text defines normalized posteriors

```text
mu_n(dx) = Z_n^(-1) exp(-n Phi_n(x)) mu_0(dx)
```

and a single Gaussian Laplace approximation `N(x_n, n^(-1) C_n)`. The explicitly checked **Assumption 1** (printed pp. 920--921) requires a unique minimizer `x_n` of the effective rate `I_n` and positive-definiteness of `nabla^2 I_n(x_n)`. **Assumption 2**, Lemma 1, and **Theorem 2** (pp. 923--925) additionally impose a limiting positive-definite Hessian, uniform off-ball energy lower bounds, third derivative control, and an integrable global envelope. Under those hypotheses Theorem 2 concludes

```text
d_H(mu_n, L_{mu_n}) = O(n^(-1/2)).
```

This is theorem-text evidence that a normalized probability-law Laplace conclusion is established methodology. It does not assert total variation for R7, nor does it provide a theorem about a mass that escapes to infinity.

## Hypothesis and conclusion comparison

| Feature | Primary theorem text | R7 exact family | decision |
| --- | --- | --- | --- |
| Ambient parameter domain | Bayesian inverse-problem parameter space; the theorem uses a normalized posterior rather than compact support | `R^2` with a fixed Gaussian prior | Same broad posterior/Laplace setting does not itself decide inclusion. |
| Minimizer set of leading likelihood rate | Assumption 1: one unique minimizer | `Phi_alpha=0` on all of `{y=0}` | **Fails directly.** R7 cannot instantiate the checked theorem with its likelihood rate. |
| Quadratic nondegeneracy | positive-definite Hessian at the minimizer and positive-definite limit required | normal Hessian `a_alpha(x)^2`; it tends to zero along the zero fibre, and tangent direction is flat | **Fails directly.** |
| Uniform confinement away from a mode | Assumption 2 has uniform off-ball energy and global-envelope requirements | at critical/supercritical regimes the R7 marginal leading mass moves to `|x| -> infinity` | The required single-mode confinement is incompatible with the R7 escape mechanism. |
| Conclusion type | Hellinger convergence to one Gaussian | marginal TV convergence after an R7-specific rescaling/logarithmic coordinate | The conclusion types are related normalized-law methods, but neither conclusion contains the other without further work. |
| Exact `log log` normalizer and three `alpha` regimes | no such displayed conclusion in the checked theorem | present only for the exact R7 family | Not covered by this source. |

The first two failures are sufficient for a theorem-level **non-inclusion**: the SSW theorem does not prove R7's exact-family classification. This is a comparison of explicit hypotheses, not an argument from a literature search gap.

## What this changes, and what it does not

* It removes any suggestion that merely proving a normalized-law convergence is intrinsically new; this conclusion type already has a primary comparator under its hypotheses.
* It identifies the actual R7 distinction that must be searched: a noncompact manifold of minimizers with normal coercivity deteriorating only at infinity, followed by an explicit escaping normalized law.
* It does **not** exclude other degenerate, multiple-minimum, noncompact, or singular-learning results. The displayed May 2000 Watanabe author-manuscript theorems and the recovered published 2001 Theorems 1--2 are non-including at their stated scopes; the current published-text record is `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`. Compact-support logarithmic comparators are recorded in `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`.

The only justified project status is therefore **`priority_unverified`**. This comparator cannot make R7 submission-ready or support a firstness claim.
