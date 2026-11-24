# Journal eligibility evidence: R4 proof-closure route (2026-09-23)

**Status:** scope/format evidence recovered; Q2 classification **unverified**.
The historical filename is retained because this is the P0 journal task, but
the selected proof-closure route is R4 under
`R4_R7_CONVERGENCE_SCORECARD_20260923.md`.

## Candidate and scope

| Field | Evidence |
| --- | --- |
| Candidate | *Journal of Mathematical Analysis and Applications* (JMAA) |
| Manuscript fit considered | R4's narrow scalar real-analysis/Laplace-asymptotics theorem with a normalized-TV conclusion; no claim that the journal will judge it suitable |
| Official-page retrieval | 2026-09-23 HKT, `https://www.sciencedirect.com/journal/journal-of-mathematical-analysis-and-applications`, HTTP response retained outside the repository as `/tmp/jmaa_scope_20260923.html`, SHA-256 `b8dc67f7ee4622c7baa0a53f1d1d1f4bfbbff6a38c71416d68621a96bb2cd61d` |
| Scope/author guidance | Existing reproducibility record `manuscript/submission/ARXIV_PREFLIGHT.md` identifies the publisher page as exposing mathematical-analysis areas and the current Guide for Authors; this must be rechecked at actual submission |
| Current manuscript boundary | R4 remains a conventional scalar theorem with comparator gate open; it is not submission-ready |

## Ranking-provider gate

No dated provider record has been recovered that jointly identifies the
applicable year, mathematics category, ranking system, and Q2 quartile for
JMAA. The public publisher page is not a ranking provider. Therefore:

```text
Q2: unverified
journal fit: conditional scope candidate only
submission eligibility: open
```

At the time of an actual submission decision, retrieve and archive the exact
provider page used by the author/institution, its category and year, and the
journal identifier; then update this record. A current title or publisher page
must not be used to infer a quartile.

## Retrieval validation (2026-09-23 HKT)

The retained `/tmp/jmaa_scope_20260923.html` was re-hashed on this date and
matches the recorded SHA-256
`b8dc67f7ee4622c7baa0a53f1d1d1f4bfbbff6a38c71416d68621a96bb2cd61d`.
It is an HTML document containing the JMAA publisher-page identity, so it is
usable as a dated, local reproduction of the earlier **scope-page** retrieval.

A fresh unauthenticated `curl -L` request to that same official URL at
2026-09-23 20:45:58 HKT returned HTTP 403 Cloudflare challenge HTML (SHA-256
`71b208a7a7acb580098a87a44fd453b7119013838cd5ef14350981b32001a8a4`),
not a current readable scope page. Thus the fresh public-web route is
`source_limited`; it neither invalidates the retained dated artifact nor
upgrades it into live ranking evidence.

No ranking-provider document was found or used in this validation. The exact
disposition remains:

| Question | Status | Evidence boundary |
| --- | --- | --- |
| Publisher identity / conditional scope candidate | `verified` for the retained 2026-09-23 artifact | It says nothing about editorial acceptance or suitability. |
| Current public-page re-fetch | `source_limited` | The 403 challenge is not page content. |
| Year/category/provider/quartile jointly documented | `unverified` | No provider page has been retained. |
| Q2 status or submission eligibility | `unverified` | No inference is permitted from publisher scope, indexing, title, or prior JMAA publication. |
