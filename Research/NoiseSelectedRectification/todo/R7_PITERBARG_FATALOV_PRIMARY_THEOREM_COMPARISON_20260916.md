# R7 Piterbarg--Fatalov (1995) primary theorem-page comparison (2026-09-16)

Status: **readable primary text re-recovered and the relevant theorem pages
re-checked on 2026-09-16.** This is a bounded hypothesis/conclusion
comparison. It does not establish priority, novelty, an exhaustive literature
screen, a general noncompact theorem, Q2 fitness, or submission readiness.

## Comparison object and decision rule

The R7 object is the explicit Gaussian small-noise family in
`manuscript/r2_beta_phase/log_tail_section.tex`, together with the stated
log-power refinements. Its likelihood minimum set is the noncompact line
`{(x,0): x in R}`. In its escape phases, normal coercivity is positive at each
finite base point but decays at infinity, and the result is a normalized
total-variation limit only after an escape-dependent coordinate change.

A Piterbarg--Fatalov (1995) statement directly includes this object only if
its displayed hypotheses and conclusion collectively permit: a noncompact
minimum set (or escaping leading mass), degeneration of normal coercivity at
infinity, and a normalized escape-law conclusion. A scalar exact asymptotic
with a compact minimum manifold or a finite set of boundary minima does not
meet that test.

## Recovered primary text and identity check

The source is V. I. Piterbarg and V. R. Fatalov, *The Laplace method for
probability measures in Banach spaces*, *Russian Mathematical Surveys* 50(6)
(1995), 1151--1239, DOI
<https://doi.org/10.1070/RM1995v050n06ABEH002635>, Math-Net.Ru ID `rm1122`.

The 2026-09-16 replay used the Math-Net.Ru English full-text PDF endpoint,
which is a public legitimate primary archive:

```sh
curl -L --max-time 120 -A 'Mozilla/5.0' -sS \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=1122&what=fullteng&option_lang=eng' \
  -o /tmp/r7_pf_mathnet_english_20260916.pdf
head -c 8 /tmp/r7_pf_mathnet_english_20260916.pdf | xxd
sha256sum /tmp/r7_pf_mathnet_english_20260916.pdf
pdfinfo /tmp/r7_pf_mathnet_english_20260916.pdf | rg 'Pages|File size'
pdftotext -f 14 -l 23 -layout \
  /tmp/r7_pf_mathnet_english_20260916.pdf \
  /tmp/r7_pf_pp1164_1173_20260916.txt
```

| check | result |
| --- | --- |
| first eight bytes | `%PDF-1.4` |
| SHA-256 | `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a` (matches the 2026-09-14 recovery byte-for-byte) |
| `pdfinfo` page count | 89 |
| printed-page span visible in text | 1151--1239 |
| extracted first page | title, both authors, `Russian Math. Surveys 50:6 1151--1239`, contents listing §1--§8 |
| theorem pages read | printed pp. 1164--1172, conditions (A1)--(A4) and (B1) and (C1)--(C5), Theorems 3.1--3.4, Lemma 3.1 |

The Math-Net.Ru landing page for this article is
<https://www.mathnet.ru/eng/rm1122> (Russian version:
<https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=rm&paperid=1122&option_lang=rus>).
The English page was used to confirm the bibliographic header, the journal,
volume, issue, printed pages, DOI, and Math-Net ID; the verbatim theorem
text was read from the Math-Net full-text English PDF above. The IOP
subscription endpoint <https://iopscience.iop.org/article/10.1070/RM1995v050n06ABEH002635>
remained access-gated and was not used. This successful replay is
byte-identical to the 2026-09-14 record in
`R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`; the
new file is a re-statement of the bounded comparison in the same six-section
template used for Hwang (1980).

## Theorem pages read

| primary locator read | stated content | R7 comparison |
| --- | --- | --- |
| Printed p. 1164, equation (3.1), conditions (A1)--(A3) | For `J_u(H)=integral f(x) exp(-u^2 F(x)) dP_A(u x)` on a separable Hilbert space, the action is `G=F+I`, with `I(x) = (x, A^{-1} x)/2` and `G(x)=F(x)+I(x)`. (A1) requires the covariance `A` to be injective. (A2) requires `f,F in C^infty(H)` with stated polynomial `f`-growth and a lower-boundedness `F(x) > -b_3 ||x||^2 - b_4`. (A3) requires `G` to have a **unique** minimum point `x_0` in `H`. | The R7 likelihood minimum fibre is the entire noncompact zero line `{(x,0): x in R}`, so the **uniqueness** premise (A3) of Theorem 3.1 fails for R7. R7 also has `F` depending on the residual (effectively a fixed `F` and the noise tilt `I` for the displayed base Gaussian), so (A1) injectivity is plausible at the displayed covariance, but (A3) is a structural block. |
| Printed pp. 1165--1166, Theorem 3.1 and equation (3.4) | Under (A1)--(A3) and a non-degenerate Hessian `G''(x_0)` (kernel `{0}`), Theorem 3.1 gives an asymptotic expansion `exp(u^2 G(x_0)) J_u ~ sum_j a_j(x) dP_C(x) u^{2j}`. The principal term in the unnormalized scalar integral is `(2 pi)^{-k/2} f(x_0) (det(I + A F''(x_0)))^{-1/2} u^{-k}`. | R7 has a degenerate minimum along the entire `{(x,0)}` line (the zero direction has zero second-order cost), so the non-degeneracy assumption of Theorem 3.1 fails by design; even on the one-dimensional slice, R7's escape mode is order-1 in the small-noise parameter in the displayed log-power law, whereas Theorem 3.1's expansion is in `u^{-2j}` increments. The conclusion is an unnormalized scalar asymptotic, not a normalized escape-coordinate TV law. |
| Printed p. 1166, condition (A4), Theorem 3.2, equation (3.6) | If `x_0` is *simply degenerate* (the kernel `K = ker G''(x_0)` is one-dimensional) and along the kernel direction `G(x_0 + z e + Phi(z e)) = G(x_0) + (lambda / k) z^k + O(z^{k+1})` with `k >= 4` an even integer, then the principal term of the expansion has a `u^{-1+2/k}` prefactor and an explicit one-dimensional Gaussian integral `int exp(-z^k) dz`. The remainder (3.6) is still an unnormalized scalar asymptotic. | R7's zero-direction degeneracy is not the one-dimensional "simply degenerate" case of Theorem 3.2: the R7 minimum set is an entire noncompact line, not a single point, and along the `x`-direction the second-order cost of `G` is identically zero on the zero set (no quadratic curvature in the tangent at any zero-fibre point). The Theorem 3.2 implicit-function decomposition `H = K (+) K_perp` therefore does not match R7's geometry. R7 also asks for a normalized probability law after an escape coordinate change; Theorem 3.2 only returns the unnormalized scalar. |
| Printed p. 1167, Lemma 3.1 (on minimum points and logarithmic asymptotics) | Under the (3.3)(b) lower bound on `F`, the set `M` of minimum points of `G` on `H` is **non-empty and compact**; for any `x_0 in M`, `x_0 in Dom(A^{-1/2})`, `G'(x_0) = 0`, and `lim_{u -> infty} u^{-2} log int exp(-u^2 F) dP_A(u x) = -G(x_0)`. | Lemma 3.1 explicitly states the minimum set is **compact**. R7's zero fibre `{(x,0): x in R}` is closed but **non-compact**, so the Lemma 3.1 minimum-set compactness premise does not apply to the R7 minimum set. The logarithmic-asymptotics identity holds for the R7 likelihood minimum value `0` but the spatial support of the minimizers is not compact, and Lemma 3.1 does not export a normalized probability limit. |
| Printed pp. 1167--1168, equation (3.8), condition (B1), Theorem 3.3, principal term (3.9) | Section 3.2 introduces the minimum set `M` as a smooth manifold and reiterates that `M` is **compact by Lemma 3.1**. It requires `A` injective; `f, F in C^infty` with `f` bounded and `F` satisfying (3.3)(b); and the non-degeneracy condition `G''(x) > 0` on `N_x = (T_x M)^{perp}` for every `x in M`. Theorem 3.3 concludes that `M` is finite-dimensional, with expansion `exp(u^2 min G) J_u ~ u^{-k} int_M f(x) c(x) dV_M(x) + ...` and the manifold-integral principal term. | R7's zero/minimum fibre is a non-compact smooth curve, so the **compactness** of `M` (Lemma 3.1) and the finite-dimensionality derivation both fail at the premise level. R7's normal coercivity `1/(1+x^2)` decays to zero at infinity, so the displayed non-degeneracy `G'' > 0` on `N_x` (a uniform positive-definiteness requirement on the entire compact `M`) fails pointwise in the limit along the fibre. The conclusion is again an unnormalized scalar manifold integral, not a normalized probability limit in an escape coordinate. |
| Printed pp. 1169--1172, conditions (C1)--(C5), Theorem 3.4, Lemma 3.5 | The Banach-space boundary theorem assumes a closed `D` with a finite convex-decomposition representation, and that `G` attains its minimum on `D` at **finitely many** boundary points `x_1, ..., x_m`. (C5) requires `F, Q` twice Frechet differentiable in neighbourhoods of those `m` points, the operators `F''(x_i), G''(x_i)` injective, and a finite-determinant condition on eigenvalues of `Q_i = F''(x_i) - mu_i Q''(x_i)`. Theorem 3.4 then gives an asymptotic expansion `J_u(D) ~ sum_i f(x_i) c_i u^{-1} dP_{B_i^{-1}}(0)`. | (C4) requires **finitely many** boundary minima, whereas R7's minimum set is an entire non-compact continuum `{(x,0): x in R}`. (C5) requires injectivity of `F''(x_i), G''(x_i)` at every minimum point and a finite eigenvalue determinant; in R7 the second-order normal quadratic form degenerates along the zero direction at every point of the fibre. R7's escape mechanism is not represented in any of the Banach-space boundary hypotheses; the conclusion is again a scalar expansion, not a normalized escape law. |

## Bounded inclusion result

The re-recovered Piterbarg--Fatalov (1995) text supplies established primary
context for Gaussian Laplace integrals on Hilbert and Banach spaces, compact
minimum manifolds, finite boundary minima, and scalar exact asymptotics. At
the checked theorem scopes it does not directly instantiate the exact R7
family:

| required R7 feature | checked Theorem 3.1 / 3.2 / 3.3 / 3.4 text | decision |
| --- | --- | --- |
| noncompact minimum fibre | Theorem 3.1 needs a unique minimum (A3); Theorem 3.3 requires `M` compact (Lemma 3.1); Theorem 3.4 (C4) requires finitely many boundary minima. | not supplied |
| coercivity allowed to decay along the fibre at infinity | Theorem 3.3 requires `G'' > 0` on `N_x` for every `x in M`; Theorem 3.4 (C5) requires injectivity of `G''(x_i)`. | not supplied |
| escaping leading mass | no escaping parametrization or conclusion stated anywhere in the checked pages. | not supplied |
| normalized probability limit | stated conclusions are unnormalized scalar integral asymptotics, not normalized probability laws. | not supplied |
| total variation in an escape coordinate | no such conclusion stated. | not supplied |

This is only a non-inclusion finding for the printed statements just read. It
does not decide whether an unexamined theorem, a cited underlying
Ellis--Rosen source (`[167]`, I and II in the source's bibliography), or
another reference covers R7. R7 therefore remains `priority_unverified`.

## Remaining retrieval boundary

Hwang (1980) remains separately tracked under
`R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`. This successful
Piterbarg--Fatalov replay is byte-identical (same SHA-256, same 89 pages,
same printed span 1151--1239) to the 2026-09-14 recovery; it does not change
the R7 route status from `priority_unverified`. The unexamined underlying
Ellis--Rosen source `[167]` and the Banach-space boundary theorem's
auxiliary lemmas remain as the only natural next primary-source check; the
checked page scope above is what is currently bounded.
