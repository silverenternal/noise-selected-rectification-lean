# R7 Watanabe 2001 journal-version recovery and comparator audit

Status: **published primary text recovered and checked; direct
non-inclusion established at the displayed theorem scope; R7 priority remains
unverified.** This is a source/version and theorem-scope audit. It does not
claim that the search is exhaustive, that the R7 family is first, or that the
paper is submission-ready.

## Exact published object and recovery chain

The target is S. Watanabe, *Algebraic Analysis for Nonidentifiable Learning
Machines*, *Neural Computation* **13**(4) (2001), 899--933, DOI
[10.1162/089976601300014402](https://doi.org/10.1162/089976601300014402).
Crossref's deposited record identifies the title, author, journal, volume,
issue, printed pages, and publisher PDF route. Its response saved during this
replay has SHA-256

```text
15ed2d53bf4de603546cce960a2ccaf18e20ec94768c06ab0cd437194a09f9ab.
```

The public Internet Archive CDX index returns the following HTTP-200,
`application/pdf` capture of that MIT Press PDF route:

```text
https://web.archive.org/cdx/search/cdx?url=www.mitpressjournals.org/doi/pdf/10.1162/089976601300014402&output=json&filter=statuscode:200&fl=timestamp,original,statuscode,mimetype,digest,length&collapse=digest

20210303075353
https://www.mitpressjournals.org/doi/pdf/10.1162/089976601300014402
200 application/pdf W23UHXREFIUYPM7NANE5SCLR7X362L5P 267808
```

The index response SHA-256 is

```text
af38aaa88d07ce80273ede82a47fd31b4879d53ed73439d68640caa4e08ef248.
```

The byte stream was recovered on 2026-09-14 from the immutable replay URL

```text
https://web.archive.org/web/20210303075353id_/https://www.mitpressjournals.org/doi/pdf/10.1162/089976601300014402
```

and retained locally as `/tmp/watanabe_journal_ia_20210303.pdf`. Its evidence
is:

| check | result |
| --- | --- |
| HTTP response | `200`, `content-type: application/pdf` |
| archive memento time | `Wed, 03 Mar 2021 07:53:53 GMT` |
| archive original route | `https://www.mitpressjournals.org/doi/pdf/10.1162/089976601300014402` |
| PDF pages | 35 |
| printed pagination | 899--933 |
| PDF SHA-256 | `9b12949b4ff417de9ba0486a6772e2558531d7de35ff5be7e0466d106fd8fc1e` |
| PDF metadata | TeX output dated 2001-01-23; Acrobat Distiller 3.01; last modified 2006-02-19 |

The first printed page says `Neural Computation 13, 899--933 (2001)` and the
last page says `Received August 9, 1999; accepted May 8, 2000.` These are
directly read from the recovered journal PDF, rather than inferred from the
May 2000 author manuscript.

## Author-manuscript identity result

For comparison, the readable May 4, 2000 CiteSeerX author manuscript recovered
in `R7_WATANABE_2001_PRIMARY_TEXT_ACCESS_AUDIT_20260914.md` is 36 PDF pages
with SHA-256

```text
4c6aea7287b50ea15843199dd5ca1b1251722a5379f07a850e652b86438d67fa.
```

The published version has journal typesetting, a `LETTER` header, the
communicating editor, printed journal pagination, copyediting, and 35 rather
than 36 PDF pages. Therefore the two files are not byte-identical and are not
page-for-page identical. Their bibliographic identity is now independently
verified by the common title, author, subject abstract, and the journal's
received/accepted dates; the latter includes the author manuscript's May 4,
2000 date before publication.

More importantly for R7, the author manuscript's main-result region was
checked against the recovered journal theorem pages. The following substantive
correspondence is visible directly in both texts:

| item | May 2000 author manuscript | published journal PDF | comparison result |
| --- | --- | --- | --- |
| main-result location | PDF pp. 6--7 | printed pp. 903--904 (PDF pp. 5--6) | corresponding theorem block recovered in both |
| Theorem 1 | analytic `f(w)`, probability density `phi(w)`, largest pole and multiplicity of local zeta integral; upper bound for expected free energy | same theorem number, hypotheses, local-zeta definition, and upper bound | no mathematical difference identified in the displayed statement |
| Condition A | analytic/holomorphic extension of `psi(x,w)` over `supp phi` and the stated uniform square-integrability condition | same condition name and two displayed requirements | no mathematical difference identified in the displayed statement |
| Theorem 2 | `phi` a compactly supported smooth (`C_0^infinity`) probability density, Gaussian learning model, and bounded-error free-energy law | same theorem number, compact-support hypothesis, model, and bounded-error law | no mathematical difference identified in the displayed statement |

This supports transfer of the *specific checked Theorems 1--2 comparison* from
the author manuscript to the journal version. It does not prove that every
line, proof, or uninspected result in the two versions is identical.

## Published theorem text relevant to R7

The journal's Theorem 1 is on printed p. 903. It is an upper bound for the
expected free energy `F(n)` of an iid statistical-learning problem, stated in
terms of the largest pole and multiplicity of a local zeta integral. It is not
a theorem about a fixed deterministic small-noise Gaussian evidence integral.

Condition A begins on p. 903 and Theorem 2 is on p. 904. Theorem 2 assumes a
`C_0^infinity` compactly supported prior density, a Gaussian conditional
learning model, and Condition A. Its conclusion is the bounded-error
free-energy formula

```text
|F(n) - lambda_1 log n + (m_1 - 1) log log n| <= C_2.
```

It gives neither an exact leading constant for a deterministic evidence
integral nor a normalized posterior convergence statement. The compact prior
assumption also removes the unbounded-tail mechanism of the R7 candidate.

## Narrow comparison with the R7 exact logarithmic-tail family

The compared object is

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Z_alpha(epsilon) = E exp(-F_alpha(X,Y)^2/(2 epsilon^2)).
```

The R7 proof target is a fixed noncompact Gaussian product evidence problem.
Its regular finite-point zero fibre is `{y=0}`, its normal scale degenerates
only as `|x|` tends to infinity, and the asserted exact-family results include
the critical `epsilon log log(1/epsilon)` normalizer and marginal total-
variation escape limits.

| R7 feature | published Theorems 1--2 evidence | conclusion for this source |
| --- | --- | --- |
| fixed deterministic Gaussian small-noise evidence | journal theorems concern an iid expected free energy indexed by sample size `n` | not supplied |
| unbounded Gaussian prior essential to escape | Theorem 2 explicitly assumes compactly supported `C_0^infinity` prior | excluded by the checked Theorem-2 hypothesis |
| normal coefficient degenerating only at infinity | no fixed noncompact zero-fibre statement in the checked theorems | not supplied |
| exact `epsilon log log(1/epsilon)` constant for this tail | theorem supplies only a bounded-error `log n`/`log log n` free-energy law | not supplied |
| normalized marginal law or total-variation limit | no normalized measure or TV conclusion appears in Theorems 1--2 | not supplied |

Thus the recovered *published* Theorems 1--2 do not subsume the stated R7
exact-family theorem. They establish that singular-learning `log log` terms
are prior context; they do not support any claim that a logarithm or a
logarithmic correction is novel.

## Gate decision and remaining boundary

The former published-version identity gap is resolved sufficiently for the
actual theorem-level comparison above: the journal PDF itself is recovered,
and its relevant Theorems 1--2 have been read with page locators. The source
may now be marked **checked non-inclusion for published Theorems 1--2**.

This result does not establish a literature-wide non-inclusion, priority,
firstness, or Q2-paper readiness. The required remaining work is a broader
direct source comparison for noncompact small-noise Laplace laws and
logarithmic-tail mechanisms, with equally recoverable theorem pages and a
feature-by-feature comparison.
