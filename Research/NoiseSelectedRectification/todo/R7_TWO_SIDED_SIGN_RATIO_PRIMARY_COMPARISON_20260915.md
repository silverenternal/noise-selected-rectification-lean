# R7 two-sided reciprocal cumulative-mass criterion: closest recovered comparison (2026-09-15)

Status: **passed as a bounded readable-comparison record; priority remains
`priority_unverified`.** This record concerns the two-sided sign-marginal
criterion in `R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_EVIDENCE_20260914.md`.
It does not claim that the cited screen is exhaustive, or that the criterion
is first, general, or submission-ready.

## Exact R7 statement screened

For the exact log-power Gaussian family and fixed `eta<=1`, both sign
coefficients have the restricted form

```text
c(x)=a_+(H_eta(x^2))  (x>=0),
c(x)=a_-(H_eta(x^2))  (x<0),
0<c0<=a_+,a_-<=c1,
```

with Borel `a_+` and `a_-`.  If
`A_s(M)=integral_0^M a_s(u)^(-1) du`, then the posterior positive-sign mass
is asymptotic to `A_+(M_L)/(A_+(M_L)+A_-(M_L))`, and it converges precisely
when this ratio converges.  The scope is a sign marginal only.

## Recovered readable comparisons and feature comparison

The nearest recovered **probability-normalization** theorem is Hult and
Lindskog's measure-regular-variation theorem.  It is closer to the limiting
probability form than the scalar Tauberian source below, but it is still not
an instance of the R7 proposition.

H. Hult and F. Lindskog, *Regular variation for measures on metric
spaces*, Publications de l'Institut Mathematique 80(94) (2006), 121--140,
DOI `10.2298/PIM0694121H`, is available from the publisher at
<https://doiserbia.nb.rs/ft.aspx?id=0350-13020694121H>.  The retained
publisher PDF is `/tmp/r7_hult_lindskog_2006.pdf`, 20 PDF pages, SHA-256
`43d7324b2b4307b59eefa58cbd4c0134da506250d42ed9e21a2a260fceeca16a`;
its extraction is `/tmp/r7_hult_lindskog_2006.txt`, SHA-256
`e7b75fe436d707e2caec5dd15f82021175b92059ecbbee2a40eeebba89271ba0`.
Printed p. 127 (PDF p. 7), Theorem 3.1, was read.  Under its conic metric
space hypotheses, condition (iii) is convergence of the whole scaled measure
after division by one fixed tail-event mass, and Theorem 3.1(b) says that this
is equivalent to the paper's other regular-variation formulations.  For two
disjoint tail sectors whose boundaries have zero limiting measure, the
displayed measure convergence gives their normalized limiting masses, and
hence their limiting mass ratio, by the paper's Portmanteau framework.  This
is a sufficient regular-variation mechanism for a two-sector probability
limit; it is not a theorem about arbitrary two-branch cumulative masses.

| feature | Hult--Lindskog Theorem 3.1 | R7 two-sided criterion |
| --- | --- | --- |
| normalized tail measure | yes: condition (iii) divides `nu(t dot)` by `nu(tE)` and takes `M0` convergence | posterior sign probability is a quotient of two cutoff integrals |
| two-sector limiting weights | follows for fixed boundary-null sectors from the limiting measure | `a_+`, `a_-` may vary independently as bounded Borel functions of the escape coordinate |
| necessary/sufficient direction | iff only among the theorem's regular-variation formulations on a fixed conic measure | iff for convergence of this exact sign marginal, with no regular-variation premise |
| escape parameter | deterministic dilation `t` of one fixed measure | noise-dependent posterior family and the nonlinear cutoff `M_L` |
| conclusion strength | `M0` convergence of tail measures, normally yielding weak/setwise sector information | sign marginal only; no joint-TV conclusion claimed |
| R7 Gaussian zero fibre / normal degeneracy | absent | exact noncompact `y=0` fibre with the displayed log-power scale |

Thus the theorem records established normalized-tail probability machinery,
but cannot be applied to R7 merely by choosing two signs: R7 has no fixed
base measure subjected to conic dilation, and its arbitrary bounded Borel
branch coefficients need not make the reciprocal cumulative masses regularly
vary.  In particular, its stated boundedness alone does not place the
alternating block example in a route that assumes convergence of a normalized
tail measure.  The
separate source audit is
`R7_HULT_LINDSKOG_2006_TAIL_MEASURE_COMPARATOR_INDEPENDENT_AUDIT_20260915.md`.

The closest recovered scalar Tauberian context remains David Drasin,
but it is less direct for normalized probabilities:

David Drasin, *Tauberian Theorems and Slowly Varying Functions*, Trans. AMS
133 (1968), 333--356,
DOI `10.1090/S0002-9947-1968-0226017-4`.  The retained primary PDF and its
stable hash, together with printed theorem-page locators, are recorded in
`R7_LOGPOWER_ASYMMETRIC_PRIMARY_COMPARATOR_20260914.md`: Theorems 1 and 4
and Lemma 10 on printed pp. 335 and 348--349 were read.

| feature | Drasin theorem pages | R7 two-sided criterion |
| --- | --- | --- |
| mathematical object | scalar convolution / translation-slow variation | normalized posterior sign of a two-dimensional Gaussian likelihood |
| two independently varying branches | absent | `a_+` and `a_-` are independent bounded Borel inputs |
| ratio of two reciprocal cumulative masses | absent | necessary and sufficient for the sign marginal |
| noncompact zero fibre and decaying normal scale | absent | exact `y=0` zero line with the displayed log-power scale |
| normalized sign or TV conclusion | absent | sign marginal only; no joint-TV conclusion claimed |

Thus Drasin supplies readable context for the classical scalar
slow-variation/Tauberian mechanism, but neither its displayed hypotheses nor
its conclusion instantiate the R7 proposition. Together the two recovered
sources verify bounded comparison statements only. They leave open whether
other literature contains a closer result and cannot support priority or
firstness wording.

## Falsification boundary

The Hult--Lindskog comparison would fail if the R7 posterior family could be
shown to arise from a fixed conically scaled measure satisfying its condition
(iii), or if its theorem allowed arbitrary bounded Borel branch inputs without
normalized tail-measure convergence. The Drasin comparison would fail if its
read theorem text contained a two-branch normalized probability ratio or the
Gaussian noncompact-fibre model. The printed theorem-page descriptions and
retained extractions record neither. The mathematical criterion itself would
fail without the uniform
two-branch cutoff estimate, equal sign factors, or full-range traversal of
`M_L`; each is independently checked in
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`.

## Disposition

The source gate needed for bounded manuscript wording is met: the manuscript
may state the exact restricted proposition and its limitations, while citing
the existing scalar-context comparison in its general comparison section.
No priority gate is met; the R7 route remains `priority_unverified`.
