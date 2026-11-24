# R4 Connor--Curtis--Farrelly public recovery replay (2026-09-23)

**Disposition: `source_limited` at theorem level.**  This is a fresh,
reproducible public-access check of the closest R4 comparator.  It does not
read a theorem, prove inclusion or non-inclusion, establish priority or
originality, or bear on journal ranking, Q2, or submission readiness.

## Object and required evidence

Target:

> J. N. L. Connor, P. R. Curtis, and D. Farrelly, *The uniform asymptotic
> swallowtail approximation: practical methods for oscillating integrals with
> four coalescing saddle points*, *Journal of Physics A: Mathematical and
> General* 17 (1984), 283--310, DOI
> [`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016).

For the R4 scalar positive-real normalized-law manuscript theorem, a usable
comparison needs readable primary pages containing the displayed integral and
contour, hypotheses and uniformity domain, and conclusion/error statement.
Only those pages could decide the previously fixed P/U/N/S items:
positive-real evidence family (P), uniform collision neighbourhood (U),
normalized-TV or comparable law conclusion (N), and
separated-to-coalescing matching (S).  Metadata, a title, an abstract, an
indexing record, or a publisher challenge cannot decide any item.

## Commands and retained response evidence

Commands were run on 2026-09-23 HKT with `curl -L --max-time 30 -A
'Mozilla/5.0'`; files named below are retained transiently under `/tmp` for
this replay, not as article copies.

| Route | URL / command target | Response check and SHA-256 | Result |
| --- | --- | --- | --- |
| OpenAlex work record | `https://api.openalex.org/works/https://doi.org/10.1088/0305-4470/17/2/016` | JSON; `d98703c91b4f8daf58cbce886d9213446054f918a25c00daba03466d6eb4c69c` | The record identifies the exact DOI; its top-level `is_oa` field is `null`, `best_oa_location` is `null`, and its sole listed location is `is_oa: false` with `pdf_url: null`. |
| Unpaywall work record | `https://api.unpaywall.org/v2/10.1088/0305-4470/17/2/016?email=research.audit%40example.org` | JSON; `5dd9d7df4ae56fb58f5a77e887ffb8ba05487faefee9e1738403c3ff956db357` | The record says `is_oa: false`, `oa_status: closed`, `best_oa_location: null`, and `oa_locations: []`. |
| Crossref metadata | `https://api.crossref.org/works/10.1088/0305-4470/17/2/016` | JSON; `a27042b7d482acd24e8fdb4ab6d4705b66f2ea7cc89afc431aac1846048b4cfe` | It confirms the exact title/DOI and only exposes IOP's landing page plus legacy stacks link.  It supplies no text or theorem locator. |
| IOP PDF path | `https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016/pdf` | HTML (14,371 bytes), `55a297dd72aba63a7168030077be2075a577fb7c72f772d4843c013b7869628c`; headers show a 302 to `validate.perfdrive.com` then `content-type: text/html` | No PDF/article page was returned. |
| Crossref legacy stacks path | `http://stacks.iop.org/0305-4470/17/i=2/a=016/pdf` | HTML (14,371 bytes), `af2a0a4ae0ff319c26c9d638798bb3d52a0daaeceb1bbb83db3e5c9f189b6dd2`; redirects through the issue path to the same validation HTML | No PDF/article page was returned. |
| ADS legacy full-text attempt | `https://articles.adsabs.harvard.edu/cgi-bin/nph-iarticle_query?1984JPhA...17..283C&defaultprint=YES&filetype=.pdf` | HTML 404, `dffdb1fa011bf40363109ac00c2737238871119f2447ddedcad57317ca285f4f` | The attempted bibcode endpoint exposed no scan or text. |

`file` classified the IOP, stacks, and ADS responses as HTML, not PDF.  The
IOP/stacks URLs are separate access shapes of the same publisher object, so
this replay counts them as corroboration of an access boundary, not separate
literature comparisons.

## Theorem-level result

No readable Connor--Curtis--Farrelly theorem, equation, or article page was
recovered.  The exact decision table therefore remains:

| R4 item | Required source text | Current status |
| --- | --- | --- |
| P | Integral/contour and stationary-point conditions | `unread` |
| U | Stated control-parameter domain/uniformity | `unread` |
| N | Normalized-law and metric conclusion | `unread` |
| S | Stated matching regime/conclusion | `unread` |

The prior audit
[`R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md`](R4_CONNOR_CURTIS_FARRELLY_PRIMARY_COMPARATOR_AUDIT_20260915.md)
remains the governing P/U/N/S comparison record.  This replay confirms its
public-web `source_limited` status; it does not strengthen that disposition to
`verified`, `subsumed`, or `non-subsumed`.

## Next lawful route

The remaining route is authenticated institutional access or documented
library document delivery for the cited volume/pages.  If received, retain an
access date and file hash, record printed theorem/equation pages, transcribe
the primary source's actual hypotheses/conclusion, and then fill the P/U/N/S
table.  Until then the R4 comparator gate remains open and
`priority_unverified`.
