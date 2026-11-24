# R4 coalescing-contact: primary-source priority audit

Status: **`priority_unverified`; not eligible for a firstness or
high-originality submission claim.**  This is a theorem-level source audit of
the joint R4 package, rather than an argument from titles, abstracts, or a
failure to find a paper.  It uses the recovered primary pages documented in
`R4_COALESCING_CONTACT_PRIMARY_TEXT_RECOVERY_20260914.md` and the proved
scope in `R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md`.

## Exact candidate being tested

For positive integers `m,n`, bounded continuous `rho` with `rho(0)>0`, and

```text
r_tau(x) = x^m (x-tau)^n,
E_{eps,tau}(A) = integral_A rho(x) exp(-r_tau(x)^2/(2 eps^2)) dx,
delta_eps = eps^(1/(m+n)),
```

the candidate is the following *joint* claim.

| Label | Precise target | Current mathematical status |
| --- | --- | --- |
| T1 | At `tau=delta_eps lambda`, compact-`lambda` uniform evidence law with profile `H_{m,n}(lambda)` | proved conventionally |
| T2 | The associated scaled, normalized physical laws converge uniformly on compact `lambda` sets in total variation | proved conventionally |
| M1 | `H_{m,n}(lambda)=C_m lambda^(-n/m)+C_n lambda^(-m/n)+o(...)` as `lambda -> +infinity` | proved conventionally |
| T3 | Two-parameter separated original-variable expansion for every `tau/delta_eps -> infinity` | proved conventionally in `R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md` |

The completed T3 closes the scalar analytic package. It still must pass the
source gate below before it could be called new.

## Recovered primary sources

| Source | Recovered text and exact checked locator | Hypotheses/conclusion actually checked |
| --- | --- | --- |
| N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*, **Analysis** 3 (1983), 221--249, DOI `10.1524/anly.1983.3.14.221` | CWI report TW 224/82, public PDF `https://ir.cwi.nl/pub/6731/6731D.pdf`, SHA-256 `f36f5cc3050b4d77db16d1393a4f6b8db49cc6a55e81b40e4a295bb74252c14d`; report pp. 1--3 and Theorem 3.3 on p. 11 | A Gamma/Laplace family in which endpoint `t=0` coalesces with one moving **simple** saddle `t=mu`.  Theorem 3.3 gives a `z -> infinity` expansion uniform for `mu >= 0`. |
| N. M. Temme, *Laplace type integrals: transformation to standard form and uniform asymptotic expansions*, **Quart. Appl. Math.** 43 (1985), 103--123, DOI `10.1090/qam/782260` | CWI submitted-version PDF `https://ir.cwi.nl/pub/10721/10721D.pdf`, SHA-256 `1044984155f2bfd0febce1fde9a330010b82ae520f8e169f7258fa22541d66c0`; published pp. 103--109, especially (2.2), (2.4), Theorem 2.1 (p. 107), Theorem 3.2 (p. 109) | The transformation assumes a monotone `q` and a unique **simple positive saddle**; it produces a standard form and uniform expansion. |
| R. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby Stationary Points and Algebraic Singularities*, **Indiana Univ. Math. J.** 17 (1968), 533--559, DOI `10.1512/iumj.1968.17.17033` | Publisher scan `http://www.iumj.indiana.edu/IUMJ/FTDLOAD/1968/17/17033/pdf`, SHA-256 `137003d9e0ecf48dbc517fb6c92f9430bf54cbced76374d0ff95d8e1dca592ef`; pp. 533--541, equations (1.1)--(2.35); pp. 541--543; Appendix I, pp. 555--558 | For distinct parameter values, Section 2 explicitly assumes **all stationary points are simple** in (2.3).  It obtains a canonical polynomial phase for an `s`-fold coalescence and a uniform remainder in (2.35).  Section 3 puts algebraic behavior in the amplitude. |
| T. Bennett, C. J. Howls, G. Nemes, A. B. Olde Daalhuis, *Globally Exact Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM J. Math. Anal.** 50 (2018), 2144--2177, DOI `10.1137/17M1154217` | Recovered 35-page repository PDF, SHA-256 and printed pp. 2147--2150 recorded in `R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md` | Its fixed analytic complex phase permits arbitrary-order adjacent degenerate saddles and gives exact remainders. It is a direct permanent-degeneracy precedent, but no checked theorem has R4's moving `tau`, positive real normalized law, compact-parameter TV statement, M1, or T3. |

The source files and page transcriptions are retained in the referenced
recovery note, so each locator is reproducible without relying on a database
snippet.

## Inclusion comparison

For our real phase

```text
f_tau(x) = -x^(2m)(x-tau)^(2n)/2,
```

the points `0` and `tau` have stationary multiplicities `2m-1` and `2n-1`.
Consequently, for `m>1` or `n>1` they are already degenerate before merging.
This fact decides the directly applicable scope of the recovered theorems.

| Candidate component | Temme 1983/1985 | Bleistein 1968 | Audit decision |
| --- | --- | --- | --- |
| A parameter-uniform crossover asymptotic | Yes, for endpoint/simple-saddle standard forms | Yes, for coalescing stationary points in analytic contour integrals | Uniform coalescence asymptotics and canonical-form methodology are classical; this aspect cannot be advertised as first. |
| Two separated, permanently algebraically degenerate contacts | The checked simple-saddle hypotheses fail | The checked simple-stationary hypothesis (2.3) fails for general `m,n>1`; Bennett et al. gives a fixed analytic arbitrary-degeneracy multi-saddle precedent | Arbitrary degeneracy is prior methodology. No recovered theorem directly instantiates the R4 moving real family. This is a scope mismatch, **not** evidence of novelty. |
| Critical exact scaling `tau=eps^(1/(m+n))lambda` | No checked formula for the R4 monomial family | No checked formula for this real algebraic family | Not supplied verbatim by the inspected pages.  Exact rescaling alone is elementary and does not establish priority. |
| Compact-uniform evidence limit T1 | Uniform asymptotic expansions, but for a different standard family | Uniform expansion/remainder for a different analytic setup | Direct inclusion not established. |
| Compact-uniform total-variation conclusion T2 for normalized real laws | No probability-law or TV conclusion located in the theorem/setup pages | No probability-law or TV conclusion located on inspected pp. 533--559 | Not supplied by these sources.  The project's `L1`-normalization proof is elementary once its envelope is known; absence here is not a firstness result. |
| Explicit separated-end constants M1 | No checked two-degenerate-root matching law | Appendix I discusses separated groups and nonuniform expansions, pp. 557--558, but no checked formula equals M1 | Direct inclusion not established. |
| Original-variable two-parameter statement T3 | No checked theorem | No checked theorem | Not supplied by the inspected source theorems; absence of a located theorem is not priority evidence. |

The `m=n=1` subcase is closer to Bleistein's simple-stationary framework,
but the audit does not assert inclusion without verifying its contour,
analyticity, and global-transformation conditions for that subcase.

## Normalized-law literature gate

The recovered Temme and Bleistein sources are asymptotic-integral papers. The
separate recovery `R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md` now provides
a theorem-page audit for one normalized-law comparator:

| Source | Verifiable record | What may and may not be concluded now |
| --- | --- | --- |
| C. Schillings, B. Sprungk, P. Wacker, *On the convergence of the Laplace approximation and noise-level-robustness of Laplace-based Monte Carlo methods for Bayesian inverse problems*, **Numer. Math.** 145 (2020), 915--971, DOI `10.1007/s00211-020-01131-1`, preprint `arXiv:1901.03958` | Publisher HTML, Assumptions 1--2 and Theorem 2 (printed pp. 920--925), recovered with hash in `R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md`. It proves an `O(n^(-1/2))` Hellinger Gaussian-Laplace approximation under a unique minimizer and positive-definite Hessian. | Normalized-law distance is established methodology, but its unique nondegenerate-minimum hypotheses fail for R4's two merging, permanently degenerate contacts. This is a checked non-inclusion, not priority evidence. |
| T. Helin, R. Kretschmann, *Non-asymptotic error estimates for the Laplace approximation in Bayesian inverse problems*, **Numer. Math.** 150 (2022), 521--549, DOI `10.1007/s00211-021-01266-9`, preprint `arXiv:2012.06603` | Archived arXiv PDF recovered; Assumptions 3.1--3.3 and Theorem 3.4 require a unique global minimizer with positive-definite Hessian and a global quadratic lower bound; Theorem 5.3 retains unique nondegenerate minimizers under perturbation. | Its normalized-TV conclusion is prior methodology, but the explicit unique/nondegenerate hypotheses fail for R4's two positive-separation zeroes and fused contact. This is a checked non-inclusion, not priority evidence; see `R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md`. |

An inaccessible source is recorded as **unread**, rather than being treated as
either supporting or defeating novelty.  In particular, a total-variation
consequence in T2 cannot be called an innovation merely because the two
classical asymptotics papers do not state it.

## Decision and required next evidence

The exact joint package is neither shown to be subsumed nor cleared for
priority.  Its honest status is `priority_unverified`; it is not a viable
high-originality Q2 lead at this stage.  The reasons are independent:

1. Uniform coalescence is established prior methodology, and the search has
   recovered a fixed-phase arbitrary-degeneracy precedent, but not a
   parameter-uniform real-Laplace theorem for the R4 family.
2. The checked SSW and Helin--Kretschmann normalized-law comparators exclude
   R4 by their unique, nondegenerate-minimum hypotheses, while a direct
   uniform degenerate/multiple-minimum real-Laplace or normalized-law theorem
   remains unrecovered at theorem level.

The subsequent recovered Berglund--Gentz primary text is recorded in
`R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`. Its parameter-uniform
nonquadratic capacity crossover and two-saddle configurations strengthen the
first reason above. Its capacity/first-passage object does not directly
include R4's evidence or total-variation statement, so it leaves the precise
priority decision unverified rather than resolving it.

Before a manuscript or sprint ledger may use words such as `novel`, `first`,
or `submission-ready`, recover and annotate primary theorem pages for all of:

* uniform degenerate real Laplace integrals in which separated critical points
  are not assumed simple;
* a theorem for degenerate or multiple-minimum normalized probability-law
  distance (TV, Hellinger, or a conclusion demonstrably implying the
  candidate's TV target);
* the source governing simultaneous large-parameter/separated-root matching.

For every such text, add its stable URL or archival hash, printed theorem
page, hypotheses, conclusion, and a feature-by-feature inclusion decision.
Failure to locate such a theorem after further search must remain a search
gap, never an assertion of firstness.
