# R7 geometric Laplace primary-comparator audit (2026-09-15)

Status: **passed as a bounded theorem-page comparison; not a priority or
novelty conclusion.** The recovered theorem does not instantiate the active
R7 mechanism at its displayed assumptions.

## Recovered source

Flavien Leger and Francois-Xavier Vialard, *A geometric Laplace method*,
arXiv:2212.04376v1 (8 Dec 2022), later published in *Pure and Applied
Analysis* **5** (2023), DOI `10.2140/paa.2023.5.1041`.

The primary author manuscript was recovered directly from

```text
https://arxiv.org/pdf/2212.04376
```

on 2026-09-15 as a 47-page, unencrypted letter-size PDF:

```text
ca977c7d210d43b093f4122712563e02ca9f9e6e81dea4332e520b769588152d  PDF
```

The rendered PDF, rather than metadata, was read at printed pp. 18--20
(Assumption 3.1 and Theorem 3.1) and pp. 26--27 (Assumptions 4.1--4.2 and
Theorem 4.1). A layout-preserving text extraction was used only for search and
navigation.

## Objects compared

The active R7 family is a normalized Gaussian exponential tilt with attained
minimum line `R x {0}`. Along that line its normal coefficient remains positive
at every finite point but tends to zero at infinity. Its strongest conclusion
is a fixed-family escape-coordinate and residual-coordinate total-variation
law.

The source's Theorem 3.1 concerns an unnormalized Laplace integral on
`X x Y`, where the zero set is a graph `Sigma={(x,y(x))}`. It gives a geometric
first-order integral expansion and distributional convergence to a measure on
`Sigma`; it does not state a normalized posterior law or an escape-coordinate
TV conclusion.

## Theorem-page comparison

| Source locator | Printed hypothesis/conclusion | R7 comparison |
| --- | --- | --- |
| p. 18--19, Assumption 3.1(ii)--(v) | `Sigma` is a `C^3` graph and there are fixed `delta, lambda>0` such that `u(x,y') >= lambda |y'-y(x)|^2/2` on the complete tube `Sigma_delta`, and `u >= lambda delta^2/2` outside it. | R7 fails the uniform tube bound: for the constant-coefficient scalar member, the normal quadratic coefficient is proportional to `exp(-x^2)` and has infimum zero along the noncompact line. Thus no fixed positive `lambda` in Assumption 3.1(v) exists. |
| pp. 19--20, Theorem 3.1 and following measure interpretation | Gives a first-order expansion for `(2 pi epsilon)^(-d/2) integral exp(-u/epsilon) dr` and distributional convergence against compactly supported tests. | This is not a normalized small-noise probability law and gives neither escaped-coordinate behavior nor total variation. |
| p. 26, Assumption 4.1(ii), Theorem 4.1 | Requires one unique minimizer and a global fixed quadratic lower bound. | R7 has an entire attained minimum line, so the hypothesis fails. |
| pp. 27--28, Assumption 4.2(iv), Corollary 4.2 | Requires a fixed positive quadratic lower bound near the minimizer and a strictly positive lower bound outside one fixed ball. | R7 has no such fixed ball or exterior gap: every positive sublevel contains points `(x,0)` of arbitrarily large norm. |

## P/U/N/S screen

| Feature | Source at checked scope | R7 consequence |
| --- | --- | --- |
| P: normalized small-noise probability law | no | the source treats unnormalized integral expansions |
| U: attained noncompact minimum fibre or escape along it | partial geometry only | the graph may be noncompact, but its uniform tube/coercivity assumptions exclude R7's tail degeneration |
| N: normal coercivity allowed to deteriorate at infinity | no | Assumption 3.1(v) imposes one global `lambda>0` |
| S: escaped-coordinate distributional conclusion, especially TV | no | only compact-test distributional convergence is stated |

## Disposition

This source is close on a graph-like minimum manifold and cites Hwang, but its
uniform normal coercivity and its unnormalized/distributional conclusion leave
R7 outside the displayed theorem. The result is a finite non-inclusion for the
pages checked. It neither proves an exhaustive literature screen nor supports a
priority, originality, Q2, or submission claim. R7 remains
`priority_unverified`.
