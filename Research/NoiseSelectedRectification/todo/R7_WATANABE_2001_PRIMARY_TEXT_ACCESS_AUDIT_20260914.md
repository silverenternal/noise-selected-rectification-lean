# R7 Watanabe 2001 primary-text access audit

Status: **author manuscript recovered; published-version identity blocked;
priority unverified.** This is a reproducible access and identity audit for
the suggested closest singular-learning reference. It does not infer journal
theorem hypotheses from metadata, and it makes no novelty, priority, or
submission-readiness claim.

## Current-use supersession (2026-09-14)

The published PDF was subsequently recovered and its Theorems 1--2 were read
directly.  Therefore this file's statements that the *published-version*
identity or theorem-text gate is blocked are historical retrieval findings,
not the current R7 comparator status.  The authoritative current comparison
is `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`.  This file continues to
record the independently recovered May 2000 author-manuscript bytes, their
hash, and the bounded author-version comparison.  The update does not make
the literature search exhaustive: R7 remains `priority_unverified`.

## Target and comparison target

The target citation is S. Watanabe, *Algebraic Analysis for Nonidentifiable
Learning Machines*, *Neural Computation* **13**(4) (April 2001), 899--933,
DOI [10.1162/089976601300014402](https://doi.org/10.1162/089976601300014402),
PMID [11255575](https://pubmed.ncbi.nlm.nih.gov/11255575/).  Crossref,
PubMed, OpenAlex, and Semantic Scholar agree on that title, author, journal,
volume, issue, pages, year, and DOI.  The publisher's current article locator
is [direct.mit.edu/neco/article/13/4/899-933/6492](https://direct.mit.edu/neco/article/13/4/899-933/6492).

The object to compare is exactly the R7 logarithmic-tail family in
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
Z_alpha(epsilon) = E exp(-F_alpha(X,Y)^2/(2 epsilon^2)).
```

The relevant features are a fixed noncompact domain, a regular finite-point
zero fibre `{y=0}` whose normal scale only degenerates at infinity, and the
claimed exact-family evidence and marginal-TV limits.  At `alpha=1/2`, the
normalizer has an `epsilon log log(1/epsilon)` scale and the limiting law is
expressed in a logarithmic escape coordinate.  The comparison asks whether a
readable Watanabe theorem has these hypotheses or a conclusion that covers
them; it is not a search for the words `log log`.

## Identity and author-version trail

OpenAlex work `W2120217353`, retrieved on 2026-09-14, identifies the
publisher version as closed access and gives two historical submitted-version
records:

| record | historical original URL reported by OpenAlex | interpretation |
| --- | --- | --- |
| `pmh:oai:CiteSeerX.psu:10.1.1.182.5499` | `http://watanabe-www.pi.titech.ac.jp/%7Eswatanab/ncwata.pdf` | submitted version, not asserted to be the published version |
| `pmh:oai:CiteSeerX.psu:10.1.1.37.465` | `http://watanabe-www.pi.titech.ac.jp/~swatanab/ncwata.ps.gz` | submitted version, not asserted to be the published version |

These are legitimate author-hosted-version *locators* because the metadata
explicitly preserves the old author URL, but they are not a recovered paper.
No page, byte stream, checksum of a paper, or theorem number was obtained
from them in this environment.  Version equivalence to pp. 899--933 is
therefore also unverified.

## Reproducible retrieval boundary

All commands below were run from the repository on 2026-09-14.  They use only
public metadata/endpoints and preserve the response type, so that an access
failure cannot be mistaken for a theorem extraction.

```sh
curl -L --max-time 30 -sS \
  'https://api.crossref.org/works/10.1162/089976601300014402'
curl -L --max-time 30 -sS \
  'https://api.openalex.org/works/https://doi.org/10.1162/089976601300014402'
curl -L --max-time 30 -sS \
  'https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id=11255575&rettype=medline&retmode=text'
curl -L --max-time 30 -sS \
  'http://watanabe-www.pi.titech.ac.jp/%7Eswatanab/ncwata.pdf'
curl -L --max-time 30 -sS \
  'http://watanabe-www.pi.titech.ac.jp/%7Eswatanab/ncwata.ps.gz'
curl -L --max-time 35 -sS \
  'https://direct.mit.edu/neco/article-pdf/13/4/899/815522/089976601300014402.pdf'
```

The Crossref JSON named the same title/author/journal/pages and exposed a
publisher PDF endpoint; its response SHA-256 was
`15ed2d53bf4de603546cce960a2ccaf18e20ec94768c06ab0cd437194a09f9ab`.
The OpenAlex JSON had SHA-256
`ee6fe8698e4f8b6f31ad863d019d167dde777242cc3fe716edd8a83a4791443f`,
reported `is_oa: false`, `any_repository_has_fulltext: false`, and listed the
two old submitted-version locators above.  The NCBI MEDLINE response had
SHA-256 `8814b6e4c020eb73672f08307257f8506949d3453b8483cee614b2775451a5fd`.

The old `watanabe-www.pi.titech.ac.jp` hostname failed DNS resolution for
both HTTP and HTTPS attempts, yielding no response body.  CiteSeerX download
and summary routes did not yield a response body in this run.  The current
MIT article page and the three direct PDF patterns tried returned HTTP 403
HTML challenge pages rather than a PDF; for the displayed PDF pattern the
HTML response was 5,570 bytes with SHA-256
`2f2590da6301d0ad550bb2922e3d88e3677abf967a2b9384c61b851f6f0edbc7`.
`file` identified it as HTML, so `pdftotext` was deliberately not treated as
article evidence.  Semantic Scholar independently marked its `openAccessPdf`
as `CLOSED` with an empty URL.

## Public archive-index replay

A distinct public archive route was queried on 2026-09-14 for the precise
historical author-PDF locator:

```sh
curl --fail --location --max-time 35 --retry 1 --retry-delay 2 --silent \
  --show-error \
  'https://web.archive.org/cdx/search/cdx?url=watanabe-www.pi.titech.ac.jp/%7Eswatanab/ncwata.pdf&output=json&filter=statuscode:200&filter=mimetype:application/pdf&fl=timestamp,original,statuscode,mimetype,digest,length&collapse=digest'
```

The Internet Archive CDX response was the empty JSON array `[]`. This is an
index result for that exact URL, not proof that no author version ever
existed, and it recovers no article bytes, pages, or theorem text. It adds no
hypothesis/conclusion comparison evidence.

The abstract reproduced by Crossref and PubMed says that the paper studies
nonidentifiable machines whose true parameter set is an analytic set with
singular points, and gives a free-energy/stochastic-complexity expression
with `lambda_1 log n - (m_1-1) log log n + constant`.  This is metadata-level
context only.  It supplies neither a displayed integral nor theorem
hypotheses, domain conditions, prior conditions, remainder control, nor a
normalized-law statement.

## Fresh metadata replay

A bounded replay on 2026-09-14 queried the Crossref work record, Semantic
Scholar graph record, and Unpaywall record. The commands were:

```sh
curl -L --max-time 30 -sS \
  'https://api.crossref.org/works/10.1162/089976601300014402'
curl -L --max-time 30 -sS \
  'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1162/089976601300014402?fields=title,openAccessPdf,externalIds,publicationVenue,url'
curl -L --max-time 30 -sS \
  'https://api.unpaywall.org/v2/10.1162/089976601300014402?email=research%40example.org'
```

The Crossref response repeated only the publisher PDF/article locators
(SHA-256 `15ed2d53bf4de603546cce960a2ccaf18e20ec94768c06ab0cd437194a09f9ab`).
Semantic Scholar returned `openAccessPdf.status: CLOSED` and an empty URL
(SHA-256 `d74f0015e1f37e1d90b32531cd2a06275a04cc927fcf372977baa61f90e117a0`).
Unpaywall returned `is_oa: false`, `has_repository_copy: false`, and no OA
locations (SHA-256 `5c73d1be0bae8a9fc9c5ee517da1e143edee3ba69c42ee308a36f7a8c7acc5f8`).
These records recover no theorem body and add no hypothesis/conclusion
evidence; they only confirm that this replay has no lawful open-text fallback.

## Theorem-level comparison decision

| R7 question | primary theorem-text evidence recovered here | decision |
| --- | --- | --- |
| Does a theorem permit mass escaping through an unbounded regular fibre? | none | undecided |
| Does it permit a finite-point nonzero normal derivative tending to zero only at infinity? | none | undecided |
| Does it cover the exact `(1+x^2)^alpha` tail and its three regimes? | none | undecided |
| Does it prove the exact critical `epsilon log log(1/epsilon)` normalizer for this mechanism? | abstract only says a different singular-learning free-energy expression contains `log log n` | undecided; no transfer is licensed |
| Does it prove marginal total-variation convergence in a logarithmic escape coordinate? | none | undecided |

Accordingly, Watanabe (2001) neither proves R7 nor has been excluded as a
potential antecedent.  It cannot clear the primary-source priority gate.  A
future recovery must retain the source/version hash and pages, transcribe the
needed theorem verbatim or narrowly, and compare its actual integral,
parameter domain, prior, uniformity, and normalized-measure conclusion to the
five rows above.

## Archived submitted-version recovery and comparison

A public Internet Archive CDX query on 2026-09-14 found an HTTP-200 PDF
capture for CiteSeerX submitted-version identifier `10.1.1.37.465`:

```text
https://web.archive.org/web/20190429170459id_/https://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.37.465&rep=rep1&type=pdf
```

The recovered PDF is 36 pages, titled *Algebraic Analysis for
Non-identifiable Learning Machines*, authored by Sumio Watanabe, and dated
May 4, 2000. Its SHA-256 is

```text
4c6aea7287b50ea15843199dd5ca1b1251722a5379f07a850e652b86438d67fa.
```

This authenticates a readable author manuscript, but not page-for-page or
theorem-number equivalence to the 2001 *Neural Computation* version. The
comparison is limited to the submitted manuscript's Theorems 1--2 (printed
pp. 6--7), Condition (A), and displayed free-energy definition on pp. 5--7.

Theorem 2 assumes a `C_0^infinity` prior density and a Gaussian statistical
learning model with an analytic predictor satisfying Condition (A). It gives
the bounded-error expected-free-energy asymptotic

```text
F(n) = lambda_1 log n - (m_1-1) log log n + O(1),
```

where `F(n)` averages the logarithm of an empirical-sample likelihood
integral. Theorem 1 gives a related upper bound through poles of a local zeta
integral. Neither theorem states a fixed deterministic Gaussian small-noise
evidence integral, exact leading constant, noncompact escape coordinate, or
normalized-measure/TV convergence.

| R7 feature | Submitted-manuscript theorem text | Decision |
| --- | --- | --- |
| Fixed noncompact Gaussian product evidence | Theorems concern expected learning free energy for iid training samples. | Different asymptotic object; no direct instantiation. |
| Gaussian prior on an unbounded fibre | Theorem 2 assumes `C_0^infinity` prior density. | R7's Gaussian prior has noncompact support; a fixed compact cutoff changes the escape mechanism. |
| Exact `epsilon log log(1/epsilon)` evidence constant | Theorem 2 gives a bounded-error `log n`/`log log n` free-energy formula. | `log log` is established singular-learning context, but no R7 constant or exact integral conclusion is supplied. |
| Escaping marginal TV law | No normalized-law topology appears in checked Theorems 1--2. | Not supplied. |
| Published-version equivalence | The recovered text is a May 2000 author manuscript. | Unverified; do not attribute its pages or theorem details to the 2001 journal version. |

This closes the author-version's former `theorem-text unread` status and
establishes non-inclusion for its displayed theorems only. It does not
exhaust noncompact/singular-learning literature or establish R7 priority; the
correct status remains `priority_unverified`.

## Relation to existing audit

`R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md` already establishes
non-inclusion for the displayed compact-support theorems of Maslov--Fedoryuk
and Chebotarev. This file adds a reproducible author-manuscript comparison:
the displayed May 2000 theorems are non-including, while equivalence to the
2001 journal version remains unverified. Together they leave R7 at
**`priority_unverified`**, rather than promoting it from an incomplete source
comparison.

## Journal-version access revalidation

On 2026-09-14, a separate bounded replay queried the DOI, OpenAlex work
record, and public Internet Archive endpoints for the published PDF path.
The DOI redirected to the current MIT landing page and then returned a 5,473
byte Cloudflare challenge HTML page rather than a PDF. The retained response
has SHA-256
`675af4ae4a8f42938adaa960bf1a983bd42d801b5fd1b88a57654b386c49dffa`.

OpenAlex returned a readable 17,439 byte JSON record with SHA-256
`ec22118be18b56d59f768d01ebd8e5fc4937759eb1dbb2749b5ef7d6d58d7458`.
It marks the published location closed (`pdf_url: null`) and lists only the
two CiteSeerX submitted-version records already described above. The Internet
Archive CDX request returned HTTP 503, and its availability endpoint returned
an HTML HTTP-429 rate-limit response, not an archive record. The files are
retained under `/tmp/r7_watanabe_journal_replay_20260914/` for this run.

This revalidation recovers no published theorem text and gives no evidence
that the recovered author manuscript is identical to the 2001 journal
version. The published-version identity gate remains **unverified**; R7
remains `priority_unverified`.
