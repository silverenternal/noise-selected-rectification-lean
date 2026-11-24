# R4 coalescing-contact: primary-text recovery and scope comparison

Status: **primary texts recovered; priority remains unresolved.** This is an
addendum to `R4_COALESCING_CONTACT_TRANSITION_CANDIDATE_20260914.md`. It
records only claims that can be checked on recovered pages. It does not turn a
theorem-scope mismatch into a novelty claim.

## Candidate tested

The candidate density is

```text
rho(x) exp(-x^(2m) (x-tau)^(2n) / (2 eps^2)),
```

with `m,n >= 1`, `tau = eps^(1/(m+n)) lambda`. It jointly asks for compact
`lambda` evidence asymptotics and total-variation convergence of the
normalized scaled law, algebraically degenerate contacts before coalescence,
and the explicit separated-end matching as `lambda -> +infinity`.

## Recovered primary documents

| Source | Recovered version and verification | Exact checked locator |
| --- | --- | --- |
| N. M. Temme, *Uniform asymptotic expansions of Laplace integrals*, Analysis 3 (1983), 221--249, DOI `10.1524/anly.1983.3.14.221` | CWI report TW 224/82, public PDF `https://ir.cwi.nl/pub/6731/6731D.pdf`, 33 pp.; SHA-256 `f36f5cc3050b4d77db16d1393a4f6b8db49cc6a55e81b40e4a295bb74252c14d` | report pp. 1--3, 10--13; Theorem 3.3 on report p. 11 |
| N. M. Temme, *Laplace type integrals: transformation to standard form and uniform asymptotic expansions*, Quart. Appl. Math. 43 (1985), 103--123, DOI `10.1090/qam/782260` | CWI submitted-version PDF `https://ir.cwi.nl/pub/10721/10721D.pdf`, 21 pp.; SHA-256 `1044984155f2bfd0febce1fde9a330010b82ae520f8e169f7258fa22541d66c0` | published pp. 103--109: (2.2), (2.4), Theorem 2.1 (p. 107), Theorem 3.2 (p. 109) |
| N. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby Stationary Points and Algebraic Singularities*, Indiana Univ. Math. J. 17 (1968), 533--559, DOI `10.1512/iumj.1968.17.17033` | publisher PDF `http://www.iumj.indiana.edu/IUMJ/FTDLOAD/1968/17/17033/pdf`, 27 scanned pp.; SHA-256 `137003d9e0ecf48dbc517fb6c92f9430bf54cbced76374d0ff95d8e1dca592ef`; page images OCRed locally | pp. 533--541: (1.1)--(1.6), (2.1)--(2.35); pp. 541--543: (3.1)--(3.15); pp. 555--558: Appendix I |

The Temme (1983) publisher page was Cloudflare-challenged. The recovered CWI
report has the same title and states it would be submitted for publication;
this audit uses that recovered text, not metadata alone.

## Temme 1983 and 1985

Both texts study the Gamma/Laplace standard family

```text
F_lambda(z) = 1/Gamma(lambda) integral_0^infinity
  t^(lambda-1) exp(-z t) f(t) dt,   mu = lambda/z.
```

Temme (1983), report pp. 1--3, identifies the uniform event as coalescence of
the endpoint `t=0` with the single saddle `t=mu` of `-z t + lambda log t`;
Theorem 3.3 (report p. 11) gives a uniform expansion as `z -> infinity`,
uniformly in `mu >= 0`. Temme (1985), pp. 105--108, assumes monotone `q` and
a **unique simple positive saddle** in (2.2.d), maps the phase by (2.4), and
states its uniform expansion in Theorem 3.2 (p. 109).

| Candidate feature | Temme 1983/1985 text | Evidence-supported decision |
| --- | --- | --- |
| Uniform parameter through a coalescence | Yes, endpoint plus one simple saddle in a Gamma family | Serious directly relevant methodology precedent. |
| Two algebraic contact minima `x^m(x-tau)^n` | No stated theorem has this phase | No direct instantiation. |
| Contacts degenerate while `tau != 0` | 1985 requires a unique **simple** saddle | The checked theorem cannot be applied as written. |
| Compact-uniform TV law of normalized physical measures | No such probability/TV result located in setup or theorem | Not directly supplied. |
| Two-end matching constants `C_m lambda^(-n/m)+C_n lambda^(-m/n)` | No such matching theorem located | Not directly supplied. |

This is not a claim that Temme's methods cannot be adapted to the candidate.

## Bleistein 1968

Bleistein's first class is a contour integral `I(k; alpha) = integral g(t)
exp(k f(t; alpha)) dt` (p. 533, (1.1)). The paper explicitly derives
expansions uniform as distinct stationary points coalesce (pp. 533--534).
Section 2 assumes that when the parameters are distinct **all stationary
points are simple**, (2.3), and that an `s`-fold coalescence has exactly order
`s` (p. 536). Under an analytic transformation to a polynomial canonical
phase it obtains (2.28), with claimed uniform remainder control in (2.35),
pp. 540--541. Section 3 treats algebraic branch points, zeroes, and poles in
the amplitude, pp. 541--543.

For the candidate phase

```text
f_tau(x) = -x^(2m)(x-tau)^(2n)/2,
```

`0` and `tau` are stationary of multiplicities `2m-1` and `2n-1` even when
`tau != 0`. Thus for `m>1` or `n>1`, the candidate violates the paper's
separated-parameter simple-stationary assumption. Its amplitude singularity
section does not repair that mismatch: our powers occur in the phase.

| Candidate feature | Bleistein 1968 text | Evidence-supported decision |
| --- | --- | --- |
| Uniform coalescence of analytic stationary points | Yes | Strong primary precedent for canonical-form uniform asymptotics. |
| General permanently degenerate minima | No under explicit simple-stationary hypothesis | No direct application to the general family. |
| Subcase `m=n=1` | Closer, subject to global contour/analytic hypotheses | No inclusion claimed without a dedicated instantiation. |
| Compact-uniform TV of normalized real laws | No TV conclusion stated in checked pp. 533--559 | Not directly supplied. |
| Explicit candidate separated-end matching formula | Appendix I notes separated groups admit nonuniform expansions (pp. 557--558), but no checked theorem gives this formula | Not directly supplied. |

Bleistein also says on p. 538 that the global one-to-one analytic
transformation required by the formal process is assumed rather than derived
in full generality. This rules out treating the paper alone as a ready-made
proof of the real-line candidate.

## Priority conclusion

The recovered primary sources establish that uniform coalescence asymptotics
and canonical-form recovery of separated regimes are classical. They do not,
on the theorem text checked here, decide whether the exact package

```text
algebraically degenerate contacts + compact-uniform normalized TV law
  + explicit separated-end matching
```

has already been published. The valid status is therefore `priority_unverified`,
not `novel`, `first`, or `subsumed`.

The next gate is a primary-text search for uniform *degenerate* Laplace
integrals with permanently multiple minima, plus Bayesian/small-noise sources
whose conclusion is a normalized-law or total-variation statement.
