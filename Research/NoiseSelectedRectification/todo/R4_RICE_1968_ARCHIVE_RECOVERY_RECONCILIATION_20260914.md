# R4 Rice 1968 archive recovery reconciliation

Status: **primary text read; `priority_unverified`.** This record resolves a
stale retrieval label in `R4_UNIFORM_DEGENERATE_REAL_LAPLACE_SOURCE_AUDIT_20260914.md`.
It does not add a novelty, priority, or submission claim.

## Exact R4 test

The tested scalar package is

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)), tau = delta lambda,
```

with bounded continuous `rho`, and targets T1 (compact-`lambda` evidence),
T2 (compact-`lambda` normalized total variation), M1 (large-`lambda`
two-root matching), and T3 (every-path separated-coalescing expansion). A
direct comparator would retain algebraically degenerate separated contacts
when `m>1` or `n>1`.

## Recovery and identity evidence

S. O. Rice, *Uniform Asymptotic Expansions for Saddle Point Integrals --
Application to a Probability Distribution Occurring in Noise Theory*,
**Bell System Technical Journal** 47 (1968), 1971--2013, DOI
[`10.1002/j.1538-7305.1968.tb01099.x`](https://doi.org/10.1002/j.1538-7305.1968.tb01099.x),
is readable as an Internet Archive primary scan:

* item: <https://archive.org/details/bstj47-9-1971>;
* text PDF: <https://archive.org/download/bstj47-9-1971/bstj47-9-1971_text.pdf>;
* recovered PDF: `/tmp/r4_rice_1968_primary.pdf`, 44 pages, SHA-256
  `06a8f5328864d99d0437727f4b6038c7eba73e17c6e32aa0faaf770e78b0feda`;
* OCR: <https://archive.org/download/bstj47-9-1971/bstj47-9-1971_djvu.txt>,
  SHA-256 `8dbbe53da3a5446560fb2d20de97b92a903ee7e168752aa1b348c406bb8781c0`.

The scan title, author, journal headers, and printed page range agree with
the DOI metadata. The former Wiley/IEEE retrieval failure remains an
access-path fact; it no longer makes this source unread.

## Read source boundary

| Printed locator | Checked content | R4 comparison |
| --- | --- | --- |
| pp. 1971--1974, abstract and Sections I--III | The object is a complex contour saddle integral and the paper develops uniform expansions for saddle/singularity and saddle/saddle interaction, with a noncentral chi-square application. | Not R4's positive real evidence integral or a normalized-law theorem. |
| p. 1975, Section IV, (6)--(13) | The interpolation construction takes the zeros `v_r` of `F'(v)` to be **simple**. | It fails for R4's separated contacts if `m>1` or `n>1`, whose stationary orders are `2m-1` and `2n-1`. |
| pp. 2002--2005, Appendix E, (111)--(123) | The two-saddle form is the Airy cubic `F(v)=v^3/3-v v_1^2+A`, with `F'(v)=v^2-v_1^2`; its nonzero-separation saddles are simple. | Classical two-simple-saddle coalescence, not R4's permanently-degenerate separated regime. |
| pp. 1990--1993, Section X | The application gives a distribution-function asymptotic. | No inspected conclusion normalizes a positive density or proves total variation. |

## Feature decision

| R4 feature | Rice (1968), checked scope | Decision |
| --- | --- | --- |
| Uniform coalescence methodology | Yes, for an analytic complex simple-saddle canonical form. | Prior methodology. |
| Permanently degenerate separated contacts | No. | Not directly included. |
| T1 and its critical scale | No R4 monomial scale or compact-parameter real evidence result read. | Not directly included. |
| T2 normalized real law in TV | No such conclusion read. | Not included. |
| M1 and T3 | No R4 two-degenerate-root matching or every-path expansion read. | Not directly included. |

This compares only the readable pages listed above. It removes the stale
`unread` label and strengthens the prior-methodology record, while R4 remains
**`priority_unverified`**.
