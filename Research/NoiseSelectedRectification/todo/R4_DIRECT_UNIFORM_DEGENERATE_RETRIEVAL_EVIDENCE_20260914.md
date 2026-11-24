# R4 direct uniform-degenerate comparator retrieval evidence

Status: **no directly subsuming primary theorem recovered.** This is a fresh,
bounded retrieval audit for the active R4 coalescing fallback. A failure to
recover a text with all requested features is a search limitation and does
not support novelty, firstness, priority clearance, or publication readiness.

## Target theorem

The sought primary result would concern a positive real Laplace family with
two or more minima which are already degenerate at nonzero separation and
whose separation varies with the large parameter. The closest intended R4
instance is

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m)(x-tau)^(2n)/(2 eps^2)) dx,
tau = eps^(1/(m+n)) lambda,
```

where `m,n >= 1`, `rho` is bounded and continuous, and the desired direct
conclusion would cover some or all of:

| R4 label | Required comparison feature |
| --- | --- |
| T1 | compact-`lambda` uniform real-evidence asymptotics at the critical scale |
| T2 | a normalized-law distance conclusion, preferably total variation |
| M1 | the separated-end two-contact matching of the canonical profile |
| T3 | an every-path joint `eps->0`, `tau->0`, `tau/eps^(1/(m+n))->infinity` expansion |

For `m>1` or `n>1`, stationary orders at `0,tau` are `2m-1,2n-1`, so a
simple-saddle theorem is not a direct comparator.

## New retrieval run

On 2026-09-14, the following API searches were replayed:

```text
Crossref query: "uniform asymptotic coalescing degenerate saddle points Laplace integrals"
Crossref query: "coalescing degenerate saddles"
OpenAlex search: "uniform asymptotic expansions coalescing degenerate saddle points Laplace integrals"
OpenAlex search: "degenerate minima Laplace asymptotics uniform parameter"
OpenAlex search: "uniform asymptotic expansion two coalescing degenerate saddle points"
```

The specific asymptotic results returned were Temme (1983, 1985), Bleistein
(1968), Rice (1968), and Bennett--Howls--Nemes--Olde Daalhuis (2018), plus
metadata-only entries on coalescing saddle expansions. No returned record was
both an accessible primary theorem and a parameter-uniform positive real
Laplace result for permanently degenerate coalescing minima. The earlier
recovered primary pages remain the closest usable theorem texts.

An accessible newer hit was T. Misumi and C. Pazarbaşı, *Exact WKB in all
sectors I: Potentials with degenerate saddles*, arXiv:2410.09511v3 (2025),
DOI `10.1007/JHEP04(2025)100`. The downloaded 63-page PDF has SHA-256
`2227dfa6469ffd2cca470344bcc24314bcc01ccf000e079cc34211d48b4005a3`.
Its pp. 1--4 formulate a second-order Schrödinger equation and explicitly
assume locally harmonic real-line saddles in (2.1)--(2.4); its object is
exact WKB/quantization, not a positive real Laplace evidence integral.
It therefore was read only as an exclusionary lead: it supplies no T1--T3 or
normalized-law theorem for R4.

The older direct lead R. Bleistein, *Uniform asymptotic expansions of
integrals with stationary point near algebraic singularity*, **Comm. Pure
Appl. Math.** 19 (1966), DOI `10.1002/cpa.3160190403`, remains **unread**:
the Wiley endpoint returned an HTML access page in the documented recovery
attempt. Its title places the algebraic feature at a singularity and cannot
be used to infer a degenerate phase hypothesis. No conclusion is drawn from
this failed retrieval.

## Closest readable primary theorems

### Bleistein (1968): moving coalescence with simple separated saddles

R. Bleistein, *Uniform Asymptotic Expansions of Integrals with Many Nearby
Stationary Points and Algebraic Singularities*, **Indiana Univ. Math. J.** 17
(1968), 533--559, DOI `10.1512/iumj.1968.17.17033`.

* Recovered publisher scan SHA-256:
  `137003d9e0ecf48dbc517fb6c92f9430bf54cbced76374d0ff95d8e1dca592ef`.
* Read locators: p. 533, (1.1); pp. 534--536, (2.1)--(2.3); pp. 539--541,
  (2.28), (2.35); pp. 541--543, Section 3; Appendix I, pp. 555--558.

For analytic contour integrals, (2.3) assumes every stationary point is
simple while the parameter values are distinct. An `s`-fold merger is reduced
by a global analytic transformation to a canonical polynomial phase; (2.28)
gives the expansion and (2.35) its uniform remainder. Section 3 concerns
algebraic amplitude singularities.

| R4 feature | Direct theorem comparison |
| --- | --- |
| parameter-uniform coalescence | Present, so this mechanism is established prior methodology. |
| permanently degenerate separated contacts | Excluded for general R4 by the explicit simple-stationary hypothesis `(2.3)`. |
| T1/M1/T3 | No checked R4 real-Laplace monomial scaling or separated-end theorem. |
| T2 | No normalized positive law or TV conclusion. |

### Bennett et al. (2018): arbitrary degeneracy with a fixed analytic phase

T. Bennett, C. J. Howls, G. Nemes, and A. B. Olde Daalhuis, *Globally Exact
Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM J. Math.
Anal.** 50 (2018), 2144--2177, DOI `10.1137/17M1154217`.

* Recovered repository PDF SHA-256:
  `4120efd9c2254d252c5fef408437f6bd0a82e528f8f70c648c398c8b57750064`.
* Read locators: printed pp. 2147--2150, Section 2, equations (1)--(12);
  pp. 2162--2163, Section 6 and (45).

For a complex steepest-descent integral, Section 2 defines order
`omega_j-1` saddles by derivative vanishing and calls `omega_j>2`
degenerate. With analytic phase/amplitude, convergent paths, and finitely
many adjacent saddles, (9)--(12) give the local expansion and exact adjacent-
saddle remainder, allowing arbitrary orders. Section 6 has a Pearcey cusp
where two of three saddles coalesce.

| R4 feature | Direct theorem comparison |
| --- | --- |
| permanently degenerate contacts | Present as fixed analytic complex-saddle methodology. |
| moving `tau=eps^(1/(m+n))*lambda` | Not present: the checked phase is fixed as `z->infinity`. |
| T1/M1/T3 | No compact separation parameter or R4 matching theorem. |
| T2 | Unnormalized complex contour object; no normalized real TV result. |

### Berglund--Gentz (2010): uniform nonquadratic crossover of capacities

N. Berglund and B. Gentz, *The Eyring--Kramers law for potentials with
nonquadratic saddles*, **Markov Processes and Related Fields** 16 (2010),
549--598, HAL `hal-00294931v2`, arXiv `0807.1681`.

* Recovered PDF SHA-256:
  `a3ba16faa7e94dacd0789d3e32031cc40bec9b4f88db679f3d6fc34cfdead61a`.
* Read locators: Theorem 3.2; Theorems 4.2 and 4.4, printed pp. 20--24;
  equations (3.10)--(3.19), (4.2)--(4.23).

Theorem 3.2 assumes a `C^5` quartic nonquadratic-saddle normal form and
unique gate and proves a sharp capacity asymptotic. Theorems 4.2 and 4.4 give
uniform pitchfork crossover capacity formulae with Bessel functions and
parameter `lambda_2/(2 epsilon C_4)^(1/2)`.

| R4 feature | Direct theorem comparison |
| --- | --- |
| parameter-uniform nonquadratic crossover | Present for capacities, establishing relevant methodology. |
| arbitrary R4 degeneracy and monomial scale | Not stated. |
| T1/T2/M1/T3 | Capacity/first-passage functional, not evidence or a normalized law; no direct inclusion. |

## Normalized-law axis and disposition

The recovered Schillings--Sprungk--Wacker (2020), Theorem 2, and
Helin--Kretschmann (2022), Theorems 3.4 and 5.3, have unique-minimizer and
positive-definite-Hessian hypotheses. Those fail at R4's two positive-
separation minimizers and fused degenerate minimum. They establish
probability-law Laplace approximation as prior methodology but do not
subsume T2. Exact locations and source hashes are in
`R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md` and
`R4_HK_PRIMARY_TEXT_RETRIEVAL_BOUNDARY_20260914.md`.

No primary text recovered in this bounded run subsumes T1--T3/M1. Conversely,
the search did recover strong partial precedents for each of coalescence,
degeneracy, and parameter-uniform nonquadratic crossover. The only supported
disposition is `priority_unverified`.
