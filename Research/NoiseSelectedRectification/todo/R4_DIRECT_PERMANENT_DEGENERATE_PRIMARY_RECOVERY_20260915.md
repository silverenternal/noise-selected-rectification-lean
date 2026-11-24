# R4 direct permanently-degenerate primary recovery: independent replay

Status: **no directly subsuming theorem recovered in this bounded replay;
`priority_unverified`.**  This is an independent source-recovery and
theorem-scope check for the R4 manuscript.  It does not establish a
literature-wide absence result, priority, novelty, journal fit, or submission
readiness.

## Target and pass condition

The target is the positive real normalized family in
`manuscript/r4_coalescing_contact/main.tex`:

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)),     tau = delta lambda,
```

where `m,n >= 1`, `rho` is bounded continuous and positive at zero.  When
`m>1` or `n>1`, the separated zeroes are already degenerate.  A source is
direct only if its stated theorem supplies, or has a displayed reduction to,
all four features below.

| Key | Required R4 feature |
| --- | --- |
| P | A positive real Laplace/Gibbs family with at least two minima that remain degenerate before their collision. |
| U | A stated parameter-uniform neighbourhood through the collision. |
| N | A conclusion about its normalized laws, in TV or a stated comparably strong metric. |
| S | A separated-to-coalescing conclusion sufficient to compare R4 M1 or T3. |

## Fresh discovery payloads

On 2026-09-15, five OpenAlex and five Crossref queries were run with
25-record responses, using respectively these exact phrases:

```text
parameter dependent Laplace integrals degenerate minimum uniform asymptotic
coalescing degenerate minima uniform asymptotics Laplace
degenerate critical points parameter uniform Laplace method
uniform asymptotic integral coalescing multiple degenerate stationary points
Gibbs measures parameter dependent degenerate minima Laplace
```

The retained payloads and SHA-256 values are:

| API | Files | SHA-256, in query order |
| --- | --- | --- |
| OpenAlex | `/tmp/r4_direct_src_oa_{0,1,2,3,4}_20260915.json` | `92796aba4ef34819118861ab382f0f7c5f85006a58e1849def0b712c3480f70e`; `27e27cded353d09c577a0447647d56d32e706db75ddb494297fcf8058cf9c8ca`; `d41296b1c792a9211e88de64f88d464ba07100bc343dcb878aba18aba446908d`; `8df61c5709699028a2c7fe46161f1a65932bf607e63e2555ec0a07ec763467f8`; `520951e81397712c6b54e955c3348d540dcaf73aa1392d716d57d3227c44abc1` |
| Crossref | `/tmp/r4_direct_src_cr_{0,1,2,3,4}_20260915.json` | `e5ef54ea7f974c7c2c98bb1fd7640b5f56fc07f27a429655b8c8c6e935f3a407`; `55cafec4c6a2f7c637ba7629308cd9d9a3f614d8f6a1c5f194ed7134446bf35d`; `5790a905ecabd3db6d2011c2dfb3260ed1268e3902dad75116bb8a2959fadf0a`; `7a5fc30b50d9385ecb539d8106aabfdbe4b10d6dc2c3d8b07f36e07bd5208b3d`; `d0f7b44498e4c68e78244a8e3bdfcf204e979e68a6a259f3ae7a086912506633` |

The lexical hits were predominantly already-audited coalescing-contour
papers, fixed-degeneracy papers, books, oscillatory-integral papers, or
unrelated PDE/physics results.  Two readable primary papers were retained and
read to theorem level below.  Neuschel (2012), *A uniform version of Laplace's
method for contour integrals*, DOI `10.1524/anly.2012.1147`, was a plausible
title-level lead, but the publisher endpoint returned a CloudFront challenge
and its former repository handle rendered a JavaScript catalogue page.  Its
theorem text was not recovered and it is therefore not used for any inclusion
or exclusion conclusion.

## Read source 1: degenerate drift is not permanently degenerate contact

M. Assal, J.-F. Bony, and L. Michel, *Metastable diffusions with degenerate
drifts*, **Annales de l'Institut Fourier** (published 2024), DOI
`10.5802/aif.3636`, was recovered from the authors' HAL record
`hal-03560118`.

* Retained file: `/tmp/r4_assal_bony_michel_20260915.pdf`, 29 pages,
  SHA-256 `b963ba2dd454ee0420e85d07d7759ffb31aa23862b67a2b453aa796c6bad5308`.
* Checked text: printed pp. 2--7, Assumptions 1--3, Theorems 1.2 and 1.7;
  and printed pp. 23--24, the Laplace-method use in the proof.
* Object: the fixed-potential semiclassical Witten Laplacian
  `Delta_f=-h^2 Delta+|grad f|^2-h Delta f`, with the fixed Gibbs state
  `exp(-f/h)` in the factorization discussion.

Assumption 2 requires the critical set of that one fixed `f` to be a finite
disjoint union of compact connected submanifolds with **nondegenerate
transversal Hessian**.  Theorem 1.2 counts exponentially small eigenvalues;
Theorem 1.7 gives a fixed-`f` Eyring--Kramers eigenvalue expansion under its
three fixed-potential assumptions.  The later Laplace calculation again uses
positive normal Hessians.  These are source-stated restrictions, not an
inference from the title.

## Read source 2: degenerate stationary points in an oscillatory problem

H. Soga, *The behavior of oscillatory integrals with degenerate stationary
points*, **Tsukuba Journal of Mathematics** 11(1) (1987), 93--100, DOI
`10.21099/tkbjm/1496160504`, was recovered from the University of Tsukuba
repository.

* Retained file: `/tmp/r4_soga_1987_20260915.pdf`, 6 pages,
  SHA-256 `82e7aa010c73dce59a62de06b002943d16a1ccca104f74ca7650d43e2d1051c6`.
* Checked text: printed pp. 93--96, introduction, assumptions (A.1)--(A.3),
  and Theorem 1.1.
* Object and conclusion: an oscillatory integral `I(sigma)` in dimensions one
  or two; Theorem 1.1 gives an absolute-value decay bound under the displayed
  stationary-point alternatives.  It is not a positive Laplace integral and
  has no normalizing integral or probability-law conclusion.

## P/U/N/S theorem comparison

| Source; theorem locator | P | U | N | S | Honest disposition |
| --- | --- | --- | --- | --- | --- |
| Assal--Bony--Michel, Assumption 2 and Theorems 1.2, 1.7, pp. 3--7 | No: it treats fixed `f`; its allowed degeneracy is along a compact critical manifold with nondegenerate normal Hessian, rather than two separated, permanently degenerate minima. | No moving collision parameter occurs in the checked hypotheses or theorem. | No normalized-law convergence: the results are Witten-Laplacian eigenvalue asymptotics. | No R4 profile or M1/T3 matching. | Adjacent metastability/degenerate-critical-manifold methodology only; not a direct R4 comparator. |
| Soga, assumptions (A.1)--(A.3), Theorem 1.1, pp. 94--96 | No positive normalized real Gibbs/Laplace law. | The large frequency is one asymptotic parameter; no moving collision family is stated. | No probability law or metric. | No R4 separated/coalescing matching. | Degenerate stationary-point analysis in a different oscillatory object; excluded from direct comparison. |
| Bras (2022), Theorems 3--6, author-version pp. 5--8, already independently audited in `R4_BRAS_2022_FIXED_DEGENERATE_GIBBS_INDEPENDENT_AUDIT_20260915.md` | Fixed degenerate finite wells only. | No collision parameter. | Weak rescaled Gibbs-law limits, not R4 TV. | No M1/T3. | Remains the closest recovered normalized fixed-degeneracy boundary, but not P+U+N+S. |
| Bennett--Howls--Nemes--Olde Daalhuis (2018), equations (9)--(12), printed pp. 2147--2150, already recorded in `R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md` | Fixed analytic complex contour phase permits arbitrary saddle order. | No moving real collision parameter in the checked theorem. | No positive normalized law. | No R4 M1/T3 theorem. | Remains the closest recovered arbitrary-order saddle boundary, not a direct real-law comparator. |

## Finite falsification test

For the concrete R4 member `m=n=2`, the phase
`x^4(x-tau)^4/2` has two degenerate minima for each `tau>0`, while
`tau=eps^(1/4) lambda` varies through their fusion.  This fails the first
Assal--Bony--Michel comparison condition in two independent ways: the source
fixes `f`, and its Assumption 2 demands a nondegenerate transverse Hessian.
It also falsifies the Soga object match because the R4 integrand is positive
and normalized after division by `E`, whereas Soga's theorem concerns an
oscillatory integral and an absolute-value bound.  This is a finite test of
non-instantiation, not a claim that either source cannot inspire a different
proof.

## Manuscript impact and disposition

The current R4 related-work prose and references need no expansion based on
these two sources: neither yields a theorem-level comparison closer than the
already cited Bras, Bennett--Howls--Nemes--Olde Daalhuis,
Berglund--Gentz, Bleistein, and normalized unique-minimum results.  No
manuscript claim, R4 status, or ledger state is changed by this record.

The source gate remains open.  A future positive route must recover readable
primary theorem pages for a *positive real*, parameter-varying family with
already-degenerate multiple minima and compare its displayed hypotheses and
conclusions to P/U/N/S.  A source unavailable at theorem-text level is a
retrieval boundary, not a comparator result.
