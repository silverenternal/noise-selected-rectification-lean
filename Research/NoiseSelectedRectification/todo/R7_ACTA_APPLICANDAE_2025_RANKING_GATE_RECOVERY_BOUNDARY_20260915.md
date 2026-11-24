# R7 Acta Applicandae Mathematicae 2025 ranking-gate recovery boundary (2026-09-15)

Status: **not cleared.** No readable, citable ranking-provider record was
recovered that joins exact identity, a `2025` edition, a mathematics
category, and the category quartile for *Acta Applicandae Mathematicae*.
This is a bounded failure record only; it makes no Q2, non-Q2, inclusion,
exclusion, submission, or acceptance claim.

## Candidate and predicate

This is a distinct R7 candidate from MedJM. The existing publisher-scope
screen calls Acta **conditional only**: its stated areas include probability
and stochastic processes, but the present proof-led R7 manuscript needs a
genuine application-facing or transferable-method presentation before it can
be selected. See `R7_Q2_JOURNAL_FIT_20260914.md` and
`R7_R4_Q2_RANKING_PROVIDER_ACCESS_AUDIT_20260914.md`. This artifact does not
upgrade that scope decision.

The ranking predicate requires one readable provider-origin record that
displays all four fields together:

1. journal title, ISSN, or source ID;
2. ranking edition `2025`;
3. an exact mathematics category; and
4. that category's displayed quartile.

Only an explicit `Q2` in that record could clear the Q2 ranking predicate.

## Identity replay

On 2026-09-15, the readable Elsevier serial-title endpoint returned HTTP
`200` minimized metadata for ISSN `0167-8019`:

```sh
curl -L --max-time 30 -sS -D acta-elsevier.headers -o acta-elsevier.json \
  'https://api.elsevier.com/content/serial/title/issn/0167-8019?httpAccept=application%2Fjson'
rg -n 'Acta Applicandae Mathematicae|0167-8019|1572-9036|24099' \
  acta-elsevier.json
```

Its returned fields identify:

| field | recovered value |
| --- | --- |
| title | `Acta Applicandae Mathematicae` |
| print ISSN | `0167-8019` |
| eISSN | `1572-9036` |
| linked Scopus source locator | `https://www.scopus.com/source/sourceInfo.url?sourceId=24099` |

This corrects the earlier non-provider-linked lookup value `23842` recorded
in the prior access audit. The identity source returns no edition, subject
category, rank, or quartile, so it does not determine the predicate.

## Provider access replay

The provider-linked SJR source URL and its Scopus counterpart were replayed
on 2026-09-15:

```sh
curl -L --max-time 30 -sS -D acta-sjr.headers -o acta-sjr.html \
  'https://www.scimagojr.com/journalsearch.php?q=24099&tip=sid&clean=0'
curl -L --max-time 30 -sS -D acta-scopus.headers -o acta-scopus.html \
  'https://www.scopus.com/sourceid/24099'
```

| requested record | actual response | predicate fields exposed |
| --- | --- | --- |
| exact SJR source ID `24099` | HTTP `403`, header `cf-mitigated: challenge`, HTML title `Just a moment...` | none: the returned body is Cloudflare verification markup, not a journal record |
| exact Scopus source ID `24099` | HTTP `403`, response text `You are unable to access scopus.com` | none: no source metadata, annual category, or quartile is visible |

The SJR response therefore cannot be read as either a positive or a negative
ranking result. The Scopus rejection likewise cannot supply its own
category/quartile or substitute for the specified 2025 provider record.

## Decision boundary

The independently fixed Acta identity and the fresh blocked provider paths do
not yield a qualifying 2025 mathematics-category/Q2 record. Acta remains a
**conditional scope candidate and rank-unverified**. R7 remains
`priority_unverified`.

The only admissible way to clear this target's ranking gate is a dated,
readable provider-origin 2025 export or screen capture that visibly contains
all four predicate fields. No manuscript or execution-ledger file was changed
by this recovery attempt.
