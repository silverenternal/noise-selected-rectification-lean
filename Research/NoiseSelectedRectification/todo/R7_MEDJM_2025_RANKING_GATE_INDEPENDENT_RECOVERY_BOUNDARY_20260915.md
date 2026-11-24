# R7 MedJM 2025 ranking-gate independent recovery boundary (2026-09-15)

Status: **not cleared.** No readable, citable ranking record recovered in
this independent replay simultaneously gives the required exact journal
identity, `2025` edition, mathematics category, and category quartile for
the scope-admissible candidate *Mediterranean Journal of Mathematics*
(MedJM). This result is an access/evidence boundary only. It makes no Q2,
non-Q2, inclusion, exclusion, submission, or acceptance claim.

## Predicate and target

The target is the scope-admissible but rank-unverified MedJM route documented
in `R7_Q2_JOURNAL_FIT_PROVIDER_PATH_AUDIT_20260914.md`. The required record
must display all of the following in one citable ranking-provider record:

1. `Mediterranean Journal of Mathematics`, its ISSN, or its provider-linked
   Scopus source ID `145249`;
2. edition/year `2025`;
3. one named mathematics category; and
4. the quartile assigned to that exact category in that edition.

Only an explicit displayed `Q2` under that predicate could clear this gate.
The journal's publisher scope remains separate evidence and does not supply a
rank.

## Independent access and metadata replay

All requests below were made on 2026-09-15. Response headers and bodies were
retained temporarily under `/tmp/r7_20260915_*` while inspected. The results
are deliberately reported field-by-field rather than treated as proxy rank
evidence.

| Route | Exact request/result | Identity | 2025 edition | Mathematics category | Quartile | Gate consequence |
| --- | --- | --- | --- | --- | --- | --- |
| SJR exact source record | `https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0` returned HTTP `403`, `cf-mitigated: challenge`, and HTML title `Just a moment...`. | absent in returned page | absent | absent | absent | SJR's actual source record was not readable. |
| Official Scopus source page | `https://www.scopus.com/sourceid/145249` returned HTTP `403`; response text says `You are unable to access scopus.com`. | absent in returned page | absent | absent | absent | No Scopus category/rank export was exposed. |
| Elsevier serial-title API | `https://api.elsevier.com/content/serial/title/issn/1660-5446?httpAccept=application%2Fjson` returned HTTP `200` minimized metadata. | present: title, print ISSN `1660-5446`, eISSN `1660-5454`, and link to source ID `145249` | absent | absent | absent | This is a useful identity anchor only. |
| OpenAlex source API | `https://api.openalex.org/sources/issn:1660-5446` returned current source metadata and mathematics-related topic/subfield labels. | present | its `counts_by_year` includes 2025 works, but this is not a ranking edition | OpenAlex topic/subfield labels only | absent | OpenAlex is not a substitute for a category-quartile provider record. |
| Public web search | A Bing title/year/quartile query returned a search-result page, not a provider-origin annual source record containing all four fields. | not a provider record | absent | absent | absent | Search snippets cannot clear this predicate. |

The source-ID identity result is independently reproducible with:

```sh
curl -L --max-time 30 -sS -D headers -o serial.json \
  'https://api.elsevier.com/content/serial/title/issn/1660-5446?httpAccept=application%2Fjson'
rg -n 'Mediterranean Journal of Mathematics|1660-5446|1660-5454|145249' serial.json
```

The query returns the exact Scopus source locator
`https://www.scopus.com/source/sourceInfo.url?sourceId=145249`, which fixes
the identity used in the blocked SJR and Scopus requests. It does not return a
year, subject-category, or quartile field.

The two blocked provider paths are reproducible with:

```sh
curl -L --max-time 30 -sS -D sjr.headers -o sjr.html \
  'https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0'
curl -L --max-time 30 -sS -D scopus.headers -o scopus.html \
  'https://www.scopus.com/sourceid/145249'
```

For the SJR request, the recorded response has `cf-mitigated: challenge` and
contains only the verification page; it does not contain MedJM's provider
record. For the Scopus request, the returned page is likewise an access
denial. Neither response can establish any rank outcome.

## Decision boundary

This replay corroborates the existing 2026-09-14 SJR recovery boundary with
fresh provider and identity paths. It does **not** establish that the journal
lacks a 2025 category or quartile, only that the necessary record was not
readable from these public routes in this environment.

To clear the R7 Q2 journal-fit gate, retain a dated provider-origin export or
screen capture that visibly joins the four predicate fields above. Until then,
MedJM remains **scope-admissible, rank-unverified**, and R7 remains
`priority_unverified`; the manuscript and execution ledger are unchanged.
