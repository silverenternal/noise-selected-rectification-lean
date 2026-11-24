# R4 coalescing-contact: Temme--Bleistein primary comparator

Status: **primary pages read; `priority_unverified`.**  This is a narrow,
theorem-level comparison for the R4 scalar package.  It records what the
checked sources do and do not instantiate; it does not infer absence of
prior art, novelty, firstness, or submission readiness.

## Exact statement tested

For integers `m,n >= 1`, a bounded continuous `rho : R -> [0,infty)` with
`rho(0)>0`, set

```text
r_tau(x) = x^m (x-tau)^n,
E_{eps,tau}(A) = integral_A rho(x)
  exp(-x^(2m)(x-tau)^(2n)/(2 eps^2)) dx,
delta_eps = eps^(1/(m+n)).
```

The completed R4 proof package consists of the following joint claims (with
their conventional proof records in
`R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` and
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`):

| Label | R4 conclusion to compare |
| --- | --- |
| T1 | At `tau=delta_eps lambda`, a compact-`lambda` uniform evidence limit with profile `H_{m,n}(lambda)`. |
| T2 | Compact-`lambda` total-variation convergence of the normalized law after `x=delta_eps y`. |
| M1 | `H_{m,n}(lambda)=C_m lambda^(-n/m)+C_n lambda^(-m/n)+o(...)` as `lambda -> +infinity`. |
| T3 | The two-term original-variable expansion along every `tau/delta_eps -> +infinity` path. |

For the real Laplace phase

```text
f_tau(x) = -x^(2m)(x-tau)^(2n)/2,
```

the roots `0` and `tau` have stationary orders `2m-1` and `2n-1`.  Hence a
general R4 member with `m>1` or `n>1` has degenerate stationary points even
at every separated value `tau>0`.

## Recovered primary texts

| Source | Recovered item | Checked theorem page |
| --- | --- | --- |
| N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*, *Analysis* 3 (1983), 221--249, DOI `10.1524/anly.1983.3.14.221` | CWI report TW 224/82, [PDF](https://ir.cwi.nl/pub/6731/6731D.pdf), 33 pages, SHA-256 `f36f5cc3050b4d77db16d1393a4f6b8db49cc6a55e81b40e4a295bb74252c14d`. The report has the paper title and was the version recovered for inspection. | Report p. 11, Theorem 3.3; setup on report pp. 1--3 and conditions on pp. 5--6. |
| N. M. Temme, *Laplace type integrals: transformation to standard form and uniform asymptotic expansions*, *Quart. Appl. Math.* 43 (1985), 103--123, DOI `10.1090/qam/782260` | CWI submitted version, [PDF](https://ir.cwi.nl/pub/10721/10721D.pdf), 21 pages, SHA-256 `1044984155f2bfd0febce1fde9a330010b82ae520f8e169f7258fa22541d66c0`. | Printed p. 107, Theorem 2.1 and condition (2.2.d); printed pp. 108--109, Theorem 3.2. |
| R. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby Stationary Points and Algebraic Singularities*, *Indiana Univ. Math. J.* 17 (1968), 533--559, DOI `10.1512/iumj.1968.17.17033` | Publisher scan, [PDF](http://www.iumj.indiana.edu/IUMJ/FTDLOAD/1968/17/17033/pdf), 27 scan pages, SHA-256 `137003d9e0ecf48dbc517fb6c92f9430bf54cbced76374d0ff95d8e1dca592ef`. | Printed pp. 533--541, especially (2.1)--(2.3), (2.28), (2.35); pp. 541--543 for the amplitude-singularity class. |

The source PDFs were replayed locally on 2026-09-14 at
`/tmp/temme1983.pdf`, `/tmp/temme1985.pdf`, and `/tmp/bleistein.pdf`; the
hashes above identify the inspected copies.  Existing page transcriptions
and broader source provenance are retained in
`R4_COALESCING_CONTACT_PRIMARY_TEXT_RECOVERY_20260914.md`.

## Theorem-level comparison

### Temme 1983

Temme studies the Gamma/Laplace family with exponential factor
`exp(-z*t + Lambda*log(t))` and uniformity parameter `mu=Lambda/z`.
Report pp. 2--3 identify the event as coalescence of endpoint `t=0` with the
single saddle `t=mu`.  Theorem 3.3 (report p. 11) states that expansion
`(3.19)` is a uniform asymptotic expansion as `z -> infinity`, uniformly for
`mu in [0,infinity)`.  Its proof controls the remainder stated in `(3.20)`.

Thus the checked conclusion is a genuine uniform Laplace expansion through
an endpoint/simple-saddle collision.  Its displayed object is an
unnormalized Gamma/Laplace integral and it has no normalized real probability
law or total-variation conclusion.  Its parameter geometry is one moving
simple saddle meeting an endpoint, rather than two separated roots that are
already stationary of orders `2m-1` and `2n-1`.

### Temme 1985

For the input integral `(2.1)`, condition `(2.2.d)` (printed p. 105) requires
that `x-mu log q(x)` be convex and have a **unique simple positive
saddle-point** `x_0(mu)`.  Theorem 2.1 (printed p. 107) establishes the
analytic transformation `(2.4)` to the Gamma standard form.  Under the
Section 3 regularity and growth conditions, Theorem 3.2 (printed p. 109)
states that `(3.7)` is uniform as `z -> infinity` for `mu >= 0`.

For general R4 members with `m>1` or `n>1`, this simple-saddle hypothesis
fails at each root for `tau>0`.  The paper's standard-form conclusion
therefore cannot be invoked as a theorem for the R4 family without a new
verification or extension.  The checked theorem also does not state T2, M1,
or T3.

### Bleistein 1968

Bleistein's Section 2 concerns an analytic contour integral `(2.1)` with
large parameter `k`.  At distinct parameter values, `(2.3)` on printed p.
535 explicitly requires all stationary points to be simple.  When `s`
parameter points coalesce, the paper assumes their merged stationary point
has exactly order `s`.  With a global one-to-one analytic transformation,
the construction gives canonical polynomial integrals in `(2.28)` and a
uniform remainder estimate in `(2.35)` on printed pp. 540--541.  Section 3
(printed pp. 541--543) permits algebraic branch points, zeros, and poles in
the **amplitude**.

This is a substantial primary precedent for uniform canonical-form treatment
of coalescing simple stationary points.  It does not directly transfer the
algebraic power from the amplitude to the R4 phase: when `m>1` or `n>1`, R4
violates its separated-parameter simplicity hypothesis.  Moreover the
checked conclusion concerns contour-integral asymptotics and supplies neither
a normalized positive real law in TV nor the exact R4 separated-root matching
claims M1/T3.  The `m=n=1` subcase is closer to the simple-stationary setting,
but this audit has not verified all contour, analyticity, and global-map
requirements needed to claim inclusion even there.

## Feature decision

| R4 feature | Temme 1983/1985 | Bleistein 1968 | Audited decision |
| --- | --- | --- | --- |
| Uniformity through a coalescence | Yes: endpoint plus one simple saddle. | Yes: analytic stationary points coalescing under its canonical-form hypotheses. | This methodology is established prior art and cannot be presented as R4 firstness. |
| Two roots permanently degenerate before merging | The 1985 simple-saddle condition excludes the general case. | The distinct-point simplicity condition `(2.3)` excludes the general case. | No direct theorem instantiation established. This is a scope mismatch only. |
| Critical power `tau=eps^(1/(m+n))*lambda` | No checked R4 monomial-family formula. | No checked R4 monomial-family formula. | Not supplied verbatim; the exact rescaling is elementary and carries no priority implication. |
| T1 compact-uniform evidence profile | Different standard integral. | Different analytic contour integral. | Direct inclusion not established. |
| T2 normalized real TV law | No checked probability or TV theorem. | No checked probability or TV theorem. | Not supplied by these pages. |
| M1/T3 explicit separated-root matching | No checked two-degenerate-root matching theorem. | Appendix I discusses separated groups, but no checked formula is T3. | Direct inclusion not established. |

## Integrity disposition

The recovered pages show that uniform coalescence analysis is classical and
that the R4 general family falls outside the **checked hypotheses** of these
particular simple-contact theorems.  They do not establish that the R4 joint
package is unpublished.  Its correct status remains `priority_unverified`.

The remaining source gate is to recover a theorem-level comparator for
parameter-uniform positive real Laplace integrals with multiple
already-degenerate minima, and then check its parameter regime, regularity,
normalization metric, and separated-root limit against T1--T3.  The relevant
fixed-phase arbitrary-degeneracy and nonquadratic-crossover boundaries are
already separately documented in
`R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md` and
`R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`.
