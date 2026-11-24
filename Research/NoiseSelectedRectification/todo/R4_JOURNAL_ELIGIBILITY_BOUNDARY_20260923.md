# R4 journal-eligibility boundary and manuscript replay (2026-09-23)

Status: **the current R4 draft builds, but no journal eligibility or quartile
can be verified.** This is a dated package and provider-boundary record. It
makes no Q2, priority, originality, desk-acceptance, or submission-ready
claim.

## Current manuscript object

The active R4 vehicle is
[`manuscript/r4_coalescing_contact/main.tex`](../manuscript/r4_coalescing_contact/main.tex),
titled *Uniform Small-Noise Transitions for Coalescing Algebraic Contacts*.
It is an eight-page scalar analysis draft: compact coalescing transition,
normalized total-variation statement, fused-boundary estimate, and
separated-contact matching for two algebraic contacts. Its own introduction
expressly excludes a general normal-form, multidimensional coarea, and
general noncompact-fibre theorem.

On 2026-09-23 HKT, two consecutive commands

```text
cd Research/NoiseSelectedRectification/manuscript/r4_coalescing_contact
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

completed successfully. The resulting current artifacts are:

| artifact | SHA-256 | observed property |
| --- | --- | --- |
| `main.tex` | `7b46fe7fcded7fdbeb67e82f53d3ac9ee55b63e4368d7161be05b44c8ac3a524` | active source |
| `main.pdf` | `297837c234f9a400fb0756710a352e172de7a1914eeeac5a70c21ed1fbd6504c` | 8 pages; PDF title matches source title; `pdfinfo` reports creation date 2026-09-23 HKT |

This replay fixes the prior source/PDF timestamp mismatch. It verifies only
that there is a current proof-review draft; a successful generic `article`
class build is not a publisher-format or journal-eligibility result.

## Required eligibility evidence and current state

A journal-fit record needs a selected journal and its official scope, plus a
named ranking provider, provider edition/year, provider category, and the
provider-returned quartile for that exact journal/category. The present state
is:

| required item | verifiable source | current R4 result |
| --- | --- | --- |
| selected journal and ISSN | author decision / publisher record | absent |
| official publisher scope | selected journal's publisher page | unavailable because no journal is selected |
| ranking provider, edition, category | named provider record | absent |
| provider-returned quartile | dated provider output for selected journal/category | absent |
| manuscript-to-scope comparison | current manuscript plus official scope | cannot begin without the preceding rows |

This is not a claim that no suitable journal exists. It is a precise
`source_limited` boundary: no target/provider/category triple has been chosen,
so there is no well-defined provider query whose result could prove a
quartile.

## Existing provider evidence

The governing dated access record is
[`R7_R4_Q2_RANKING_PROVIDER_ACCESS_AUDIT_20260914.md`](R7_R4_Q2_RANKING_PROVIDER_ACCESS_AUDIT_20260914.md).
It states, specifically for R4, that no target, provider, edition/year or
category had been selected. Its SCImago probes concern R7's named candidates,
not an R4 target; the returned Cloudflare challenge pages are therefore not
R4 quartile evidence. No provider record is imported or extrapolated from R7
to R4 here.

The current R4 submission matrix remains authoritative on the substantive
release blockers: direct comparator recovery and priority remain open even if
a future journal scope/ranking record is recovered. See
[`R4_COALESCING_CONTACT_SUBMISSION_READINESS_20260914.md`](R4_COALESCING_CONTACT_SUBMISSION_READINESS_20260914.md).

## Next evidence-producing action

Choose a single candidate whose official publisher scope plausibly accepts a
scalar asymptotic-analysis proof. Then retain: (1) the official scope URL and
access date, (2) the journal identity/ISSN, and (3) an authorized, dated
ranking-provider record naming the provider edition, exact category, and
quartile. Only after those inputs exist can a scope comparison be recorded.
If any item cannot be retrieved, retain `source_limited` rather than infer a
quartile from third-party summaries or another route's evidence.
