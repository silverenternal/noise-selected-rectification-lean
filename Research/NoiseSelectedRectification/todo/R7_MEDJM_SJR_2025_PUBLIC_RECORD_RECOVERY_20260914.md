# R7 MedJM SJR 2025 public-record recovery (2026-09-14)

## Outcome

**Recovery status: failed for the tested public paths.**  No response
available in this environment contained all of the required fields for
`Mediterranean Journal of Mathematics` (MedJM): an identity tied to Scopus
source ID `145249`, the `2025` edition, an SJR mathematics category, and that
category's displayed quartile.  MedJM's SJR rank therefore remains
**unverified**.  This record makes no Q2, non-Q2, inclusion, or exclusion
claim.

The journal identity used to construct the source-ID request is independently
recoverable from the readable Elsevier serial-title endpoint documented in
`R7_Q2_JOURNAL_FIT_PROVIDER_PATH_AUDIT_20260914.md`: MedJM has print ISSN
`1660-5446`, eISSN `1660-5454`, and Scopus source locator `145249`.

## Predicate that was tested

The required provider evidence is a readable SJR page or provider-origin
export which simultaneously displays:

1. MedJM identity by title, ISSN, or source ID `145249`;
2. SJR edition/year `2025`;
3. an exact mathematics subject category; and
4. the quartile assigned to that category.

Only a displayed `Q2` in such a record would clear the current Q2 predicate.
An annual list without an identity match, a journal page without an explicit
2025 result, a search-engine snippet, a non-SJR ranking, or a prior-year
record does not meet it.

## Replays performed

All requests below were run on 2026-09-14 from the repository root with a
30--45 second maximum time.  Their response bodies were inspected for
`Mediterranean`, `145249`, `2025`, `Mathematics`, `Quartile`, and `Q2`.

| public path | request/result | fields recovered |
| --- | --- | --- |
| Exact SJR source record | `https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0` returned HTTP `403`, `cf-mitigated: challenge`, title `Just a moment...` | none |
| Same exact source record, non-`www` hostname | `https://scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0` returned HTTP `403`, `cf-mitigated: challenge` | none |
| Same source record, mobile browser user-agent | the `www` request returned HTTP `403`, `cf-mitigated: challenge` | none |
| Explicit SJR annual mathematics list | `https://www.scimagojr.com/journalrank.php?area=2600&year=2025&order=sjr&ord=desc` returned HTTP `403`, `cf-mitigated: challenge`, title `Just a moment...` | none |
| Google Translate public rendition of the exact record | `https://www-scimagojr-com.translate.goog/journalsearch.php?q=145249%26tip=sid%26clean=0&_x_tr_sl=auto&_x_tr_tl=en&_x_tr_hl=en` returned HTTP `403`; its rendered source was still SJR's Cloudflare verification page | none |
| Jina Reader rendition of the exact record | `https://r.jina.ai/http://www.scimagojr.com/journalsearch.php?q=145249%26tip=sid%26clean=0` returned HTTP `200`, but its text was `Title: Just a moment...`, `Performing security verification` | none |
| Common Crawl exact-URL lookup | `https://index.commoncrawl.org/CC-MAIN-2026-08-index?url=www.scimagojr.com/journalsearch.php%3Fq%3D145249%26tip%3Dsid%26clean%3D0&output=json` returned `No Captures found` | none |
| Internet Archive CDX exact-URL lookup | the CDX endpoint returned the archive's `Temporarily Offline` page | none |

The direct SJR requests all returned only challenge markup.  The HTML carries
`robots`/verification content rather than a journal record, so an HTTP success
from an intermediary would still be insufficient unless it exposes the four
predicate fields above.  Neither intermediary did.

## Reproduction commands

```sh
curl -L --max-time 30 -sS -D headers -o body \
  'https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0'
curl -L --max-time 30 -sS -D headers -o body \
  'https://www.scimagojr.com/journalrank.php?area=2600&year=2025&order=sjr&ord=desc'
curl -L --max-time 45 -sS \
  'https://r.jina.ai/http://www.scimagojr.com/journalsearch.php?q=145249%26tip=sid%26clean=0'
```

## Next admissible action

Do not retry the same challenge-protected endpoints as a source of a rank
claim without a new access path.  The rank may be reconsidered only after a
dated readable SJR 2025 source record or provider-origin export is retained
with all four predicate fields above.  Until then, MedJM remains a
scope-admissible, rank-unverified candidate and R7 remains
`priority_unverified`.

