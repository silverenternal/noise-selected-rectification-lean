# R7 noncompact primary-source recovery: Piterbarg--Fatalov and Hwang (2026-09-14)

Status: **new primary landing-page evidence only; no recovered theorem text.**
This bounded access audit neither claims priority nor turns a missing PDF into
a theorem-level non-inclusion conclusion.

## Target

R7 has a noncompact likelihood-zero line `{(x,0): x in R}`. In its escape
phases, normal coercivity is positive at each finite point and decays only at
infinity; the exact-family result is a normalized total-variation law in an
escaping coordinate. A source can be used as a direct comparator only when
its readable theorem pages expose hypotheses and conclusion for those points.

## Piterbarg--Fatalov (1995)

V. I. Piterbarg and V. R. Fatalov, *The Laplace method for probability
measures in Banach spaces*, **Russian Mathematical Surveys** 50(6) (1995),
1151--1239, DOI <https://doi.org/10.1070/RM1995v050n06ABEH002635>.

The publisher page
<https://iopscience.iop.org/article/10.1070/RM1995v050n06ABEH002635> was
recovered as HTML SHA-256
`7c0a393db94b502819b87ac627a6baa8770ecefb0fefe06630be199d3a4fdfd9`.
Its advertised PDF endpoint
<https://iopscience.iop.org/article/10.1070/RM1995v050n06ABEH002635/pdf>
returned subscription/access HTML, not PDF bytes, SHA-256
`e045c97646019343ed31d3c894ef089753d3b7a212c22a855cc593a4aa6fc321`.

The public page literally lists ``3.1. The Laplace method for Gaussian
integrals taken over the whole Hilbert space: isolated minimum points'',
``3.2. The Laplace method for Gaussian integrals in Hilbert space: the
manifold of minimum points'', and ``4.2. A degenerate isolated minimum point
and the manifold of minimum points.'' It provides no theorem number/page,
hypothesis, or conclusion and says this machine lacks a subscription.

| Required R7 feature | theorem text recovered | decision |
| --- | --- | --- |
| noncompact minimum manifold | none; contents only | undecided |
| coercivity degenerating at infinity | none | undecided |
| normalized probability limit | none | undecided |
| escape-coordinate or TV limit | none | undecided |

## Hwang (1980)

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of Probability
Measures*, **Annals of Probability** 8(6) (1980), 1177--1182, DOI
<https://doi.org/10.1214/aop/1176994579>, remains a direct
normalized-measure candidate. Its advertised PDF is
<https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.pdf>.

A fresh landing replay returned an Incapsula access page, SHA-256
`59a105bf2d87cd59c58d332a904ca181cadc040269c06a148c3facb941ee18f7`.
Two direct download variants likewise returned HTML, with SHA-256
`88b72f1204944f8981ba1490ed2df5254314eb65e79a65392687dffac54e516b`
and `917bd98778442fe8f54250fb0440cff75f29388447daeff414293aa70928c95e`.
Semantic Scholar and OpenAlex point to the same PDF endpoint (response hashes
`83adbb255dfdc7f7626cd9c9cd17009d3e49def043380b59a1c4666743f04bd2` and
`6cbf9bd004a5838b09eaa30a602dbdc418c1403a923bcf7cbdebc7afefefcbf6`).
No theorem body/page was recovered, so Hwang stays on neither side of the
inclusion test. This extends
`R7_HWANG_1980_PRIMARY_RETRIEVAL_BOUNDARY_20260914.md`.

## Readable theorem/page boundary

| Primary text and locator | checked theorem scope | R7 decision |
| --- | --- | --- |
| Ievlev, arXiv:2608.02626v1, PDF pp. 5--8 and Theorem 3.23, pp. 21--22 | Assumption 2.1 requires nonempty **compact** `M`; Theorem 3.23 conditionally assembles finite scalar expansions. | Compactness fails for `{y=0}`; no escaped normalized-TV conclusion. See `R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md`. |
| Bolthausen (1987), printed pp. 203--205, Theorem (6.3) | Section 6 makes maximizing `M` compact; Theorem (6.3) gives weak convergence of a tilted law supported by `M`. | Compact/tight normalized-manifold methodology, not R7 escape. See `R7_BOLTHAUSEN_1987_COMPACT_MANIFOLD_NORMALIZED_COMPARATOR_20260914.md`. |
| Bilodeau--Tang--Stringer (2023), PDF pp. 5 and 12--13, Theorem 2.1/3.7 and Appendix D.2 | An unbounded Gamma domain is allowed, but a fixed finite mode, uniform local Hessian, and order-`n` exterior gap are required. | Those hypotheses exclude the flat noncompact fibre and escaping leading mass. See `R7_BILODEAU_TANG_STRINGER_2023_UNBOUNDED_LATENT_COMPARATOR_20260914.md`. |

Each is a bounded non-subsumption comparison to pages read. Together they do
not prove no escape theorem exists. The next source task is to recover
Hwang's five-page text or another primary theorem permitting a noncompact
minimum manifold and explicitly testing tightness/escape. R7 remains
**`priority_unverified`**.

## Replay

```sh
curl -L --max-time 30 -sS \
 'https://iopscience.iop.org/article/10.1070/RM1995v050n06ABEH002635' \
 -o /tmp/r7_piterbarg_iop.html
sha256sum /tmp/r7_piterbarg_iop.html
```
