# R4 Connor--Curtis--Farrelly index-extension replay (2026-09-23)

**Disposition: `source_limited` at theorem level.**  This bounded replay adds
two independent scholarly-index checks to the retained public recovery record.
It recovered no article text, displayed equation, theorem page, or lawful
full-text locator.  It therefore does not decide inclusion, non-inclusion,
priority, originality, journal fit, or submission status.

## Target and decision rule

The target is J. N. L. Connor, P. R. Curtis, and D. Farrelly, *The uniform
asymptotic swallowtail approximation: practical methods for oscillating
integrals with four coalescing saddle points*, *Journal of Physics A:
Mathematical and General* **17** (1984), 283--310, DOI
[`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016).

The R4 theorem comparison requires primary pages showing the source
integral/contour and stationary-point hypotheses (P), parameter domain and
uniformity assertion (U), normalized-law conclusion in TV or an applicable
equivalent (N), and separated-to-coalescing matching statement (S).
Catalogue fields and abstracts cannot decide those four cells.

## Reproducible public-index checks

Requests below used `curl -L --max-time 30 -A 'Mozilla/5.0 research audit'`
on 2026-09-23 HKT.  The JSON responses were retained temporarily under
`/tmp/r4_ccf_20260923_recovery_v2/`; their hashes make this replay
checkable without treating metadata as a copy of the article.

| Public index | Exact API request | Response SHA-256 | Read result |
| --- | --- | --- | --- |
| Semantic Scholar Graph | `https://api.semanticscholar.org/graph/v1/paper/DOI:10.1088/0305-4470/17/2/016?fields=title,year,authors,openAccessPdf,externalIds,publicationTypes,venue,url,abstract` | `39003c2500b6974ddf832f1a15127edf82af952f9dea8e628b6173b92a566c40` | Identifies the DOI and authors; `openAccessPdf.status` is `CLOSED`, its URL is empty, and `abstract` is null. No full-text URL or theorem text occurs in the response. |
| OpenAlex Work API | `https://api.openalex.org/works/https://doi.org/10.1088/0305-4470/17/2/016` | `d98703c91b4f8daf58cbce886d9213446054f918a25c00daba03466d6eb4c69c` | Identifies the exact journal, volume, issue, pages, and DOI; `has_fulltext: false`, `open_access.is_oa: false`, `any_repository_has_fulltext: false`, `best_oa_location: null`, and its sole location has `pdf_url: null`. |

These results agree with the earlier OpenAlex/Unpaywall, publisher, legacy
stacks, ADS, NTRS, archive, and version-cluster replay in
[`R4_CONNOR_CURTIS_FARRELLY_PUBLIC_RECOVERY_REPLAY_20260923.md`](R4_CONNOR_CURTIS_FARRELLY_PUBLIC_RECOVERY_REPLAY_20260923.md).
They are independent indexing corroboration of the access boundary, not
independent theorem comparisons.

## P/U/N/S disposition

| Item | Current source evidence | Status |
| --- | --- | --- |
| P | No readable integral, contour, or stationary-point page. | `unread` |
| U | No readable parameter-domain or uniformity statement. | `unread` |
| N | No readable normalized-law or distance conclusion. | `unread` |
| S | No readable matching theorem or asymptotic regime. | `unread` |

The closest read primary comparators remain Bennett--Howls--Nemes--Olde
Daalhuis (fixed analytic arbitrary-order contour saddles), Bleistein
(simple-saddle uniform coalescence), and Berglund--Gentz (nonquadratic
capacity crossover), with printed-page hypothesis/conclusion audits in
[`R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md`](R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md)
and
[`R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_20260914.md`](R4_ACTIVE_COALESCING_FALLBACK_PRIMARY_COMPARATOR_20260914.md).
Their checked scopes supply methodological and partial-feature boundaries;
they do not replace the unread Connor--Curtis--Farrelly theorem text.

## Next evidence-producing route

Public discovery indexes now agree that they expose no lawful full text for
this DOI.  A changed access credential or library/document-delivery copy of
the cited pages is required before this branch should be reopened.  On
receipt, record the supplied-file hash and printed theorem/equation pages,
then fill P/U/N/S solely from the primary text.  Until then R4 remains
`priority_unverified`.
