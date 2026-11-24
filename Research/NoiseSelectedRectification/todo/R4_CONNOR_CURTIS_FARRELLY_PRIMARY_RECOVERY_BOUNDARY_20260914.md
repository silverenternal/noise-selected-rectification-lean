# R4 Connor--Curtis--Farrelly primary recovery boundary

Status: **`unread` at theorem level; `priority_unverified`.** This bounded
source-retrieval record concerns the remaining high-relevance swallowtail lead
in the R4 direct-comparator screen. It supplies no theorem-level comparison
and supports no novelty, firstness, priority, or submission claim.

## Target and required evidence

> J. N. L. Connor, P. R. Curtis, and D. Farrelly, *The uniform asymptotic
> swallowtail approximation: practical methods for oscillating integrals with
> four coalescing saddle points*, **Journal of Physics A: Mathematical and
> General** 17 (1984), 283--310, DOI
> [`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016).

The R4 candidate is the positive real-Laplace family

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
tau = eps^(1/(m+n)) lambda.
```

For `m>1` or `n>1`, its separated contacts are already degenerate. A usable
comparison would require readable primary pages giving the source's integral,
parameter hypotheses, uniformity region, and conclusion. Only then could one
decide whether it includes any R4 target: T1 compact-scale evidence, T2
normalized-TV law, M1 separated matching, or T3 every-path expansion.

## Replayed primary-publisher recovery

All requests below were replayed on 2026-09-14 with `curl -L`; response files
are retained temporarily under `/tmp/r4_ccf_*` and identified by SHA-256. They
are retrieval evidence, not copies of the article.

| Endpoint | Observable response | Consequence |
| --- | --- | --- |
| [Article landing page](https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016) | HTTP 200 HTML, 146609 bytes, SHA-256 `22c09b3e0f8c3362cd0d17de817ddaf3afaa0a7328fc28bddea337de7f61fbc8`. Citation metadata identifies the authors, journal, volume/issue, first page, DOI, and Manchester chemistry affiliation. Its access panel says the unaffiliated computer is not registered with a subscribing institution. | Bibliography and publisher access condition are checked; no body/theorem page is present. |
| [Current PDF endpoint](https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016/pdf) | HTTP 200 with `content-type: text/html;charset=UTF-8`, 146641 bytes, SHA-256 `6a74fb59007207867b47523128d175de7e9b9613ea41fe60a73631acbba4f149`; `file` identifies HTML, not PDF. | No primary PDF recovered. |
| [Metadata endpoint](https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016/meta) and [XML endpoint](https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016/xml) | Both return 14371-byte HTML turnaway documents, not article metadata/XML; SHA-256 `92c9d3d0a6d6277fb425ec9b9e7b0d147aa7741e08c4924f3698083ef3fdd169` and `d038473f31465dc0c8342599c76c739e19c01c11cc89ecbbe19096d47db8e598`. | Neither advertised auxiliary route exposes theorem text. |
| Crossref's registered legacy [stacks PDF link](http://stacks.iop.org/0305-4470/17/i=2/a=016/pdf) | The request redirects through the IOP issue page and ultimately returns a 14371-byte HTML access/challenge page, SHA-256 `005923c72309bd510c8d151448c118e1b65d68b4f392b1557d5bde48bb842daa`. | The DOI-registered PDF link is not an alternate readable copy in this environment. |

The publisher landing-page title calls the object an ``oscillating integral''
with four coalescing saddle points. That metadata is useful for lead
classification only. It is not a substitute for the missing theorem pages and
cannot establish either inclusion or exclusion of the positive real-Laplace
R4 family.

## Repository and index replay

| Service and exact query | Reproducible result | What it establishes |
| --- | --- | --- |
| OpenAlex work lookup: `https://api.openalex.org/works/https://doi.org/10.1088/0305-4470/17/2/016` | Response SHA-256 `e0ccd5594eba261be519462ecb4d1e2258e62cdb889e88748235a7bec627f748`; work `W2104329923` is marked `is_oa: false`, `oa_status: closed`, `oa_url: null`, `any_repository_has_fulltext: false`, and has no `pdf_url`. | This index exposes no repository or OA full text. |
| Semantic Scholar DOI lookup | Response SHA-256 `6a2aa035e6f54ddf8d9a80adc95cc06bb38cfc82460eceae264e587527878f63`; `openAccessPdf.status` is `CLOSED`, its URL is empty, and the abstract is absent. | A second independent index exposes no OA PDF. |
| Internet Archive advanced search: `title:(uniform asymptotic swallowtail approximation)` | Response SHA-256 `1c69f020134cf28fbff0ada3e1b0faeaba89617a2eca2200ec9cb7a64ad383dd`; `numFound` is zero. | No exact-title IA record was found. |
| Open Library title search | Response SHA-256 `a68a51a345fbaef76433e2dc9c3af3f7f73ee9f366a07aa6e9eec27944a0f069`; `numFound` is zero. | No lending/digitized-title record was found by this route. |

These access outcomes do not show that no author manuscript, library copy, or
other lawful access path exists. They prove only that the named endpoints and
indexed OA locations did not yield readable theorem pages in this replay.

## Relation to the closest recovered R4 comparator

The closest *readable* permanently-degenerate comparator remains
Bennett--Howls--Nemes--Olde Daalhuis (2018), not this unread lead. Its primary
PDF and theorem-level comparison are recorded in
`R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`: printed
pp. 2147--2150 give a fixed analytic complex steepest-descent expansion with
arbitrary-order adjacent saddles and exact remainders. The checked theorem has
no moving separation parameter, positive real evidence measure, normalized
law/TV conclusion, R4 critical scale, M1, or T3. It is a methodological and
fixed-phase precedent, not a direct R4 inclusion decision.

Connor--Curtis--Farrelly may be closer on the number of coalescing saddles,
but its theorem hypotheses and conclusion are unknown here. It remains
`unread`, rather than being described as a positive comparator, a
non-inclusion, or a cleared novelty gap.

## Disposition

No readable Connor--Curtis--Farrelly theorem page was recovered. The R4
primary-priority state remains **`priority_unverified`**. A future recovery
must record a stable lawful locator or file hash, printed page and theorem
label, actual integral and parameter conditions, and a feature-by-feature
comparison against T1, T2, M1, and T3 before changing that state.
