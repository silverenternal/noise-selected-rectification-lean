# R7/R4 Q2 ranking-provider access audit (2026-09-14)

## Status

**Result: no current Q2 classification is verified for either route.**  This
is a bounded journal-fit audit for the one-week submission gate.  It records
what was actually accessible on 2026-09-14 and must not be read as a ranking
claim, a recommendation to submit, or an assertion about priority or
acceptance.

The controlling directives require a “current, recorded Q2 journal-fit
check” matched to the completed paper, but do not name a ranking provider,
edition/year, or subject category:

* `todo/13_q2_one_week_high_originality_submission_directive_20260914.md`,
  requirement 5;
* `todo/12_q2_fastest_submission_operating_amendment_20260914.md`, required
  paper package item 6; and
* `todo/10_q2_high_originality_one_week_requirement_20260914.md`, final
  review requirement.

Consequently, even a readable quartile from an arbitrary public database
would not establish that it is the required Q2 definition.  A valid final
record needs all of: selected journal, named provider, provider edition/year,
the exact provider subject category, a retained/exported result for that
journal, and a manuscript-to-scope comparison.

## Route and scope boundary

| route | current manuscript | actual mathematical scope relevant to desk fit | selected target |
| --- | --- | --- | --- |
| R7 | `manuscript/r2_beta_phase/log_tail_main.tex` | Exact two-dimensional Gaussian small-noise family; a noncompact regular zero fibre with a normal scale vanishing at infinity; evidence asymptotics and normalized/total-variation limits.  The current manuscript expressly excludes a general noncompact-fibre or NSR-S theorem. | No target selected.  The pre-existing desk-fit shortlist has three conditional or excluded Springer titles. |
| R4 | `manuscript/r4_coalescing_contact/main.tex` | Scalar positive evidence integrals for two algebraic zeroes coalescing at the noise scale, including compact-uniform evidence and normalized total-variation limits.  It is not a general multidimensional normal-form theorem. | **None.** `R4_COALESCING_CONTACT_SUBMISSION_READINESS_20260914.md` records “No journal shortlist or style file has been chosen.” |

R7's publisher-scope record is `todo/R7_Q2_JOURNAL_FIT_20260914.md`; it
correctly makes no Q2 assertion.  Its candidate set is:

| journal | stable identifier used for rank lookup | publisher scope page checked 2026-09-14 | manuscript-scope result |
| --- | --- | --- | --- |
| Acta Applicandae Mathematicae | ISSN-L `0167-8019` | <https://link.springer.com/journal/10440/aims-and-scope> | Conditional only: its stated areas include probability/stochastic processes, but R7 still needs a genuine applicable-method or application-facing presentation. |
| Journal of Applied Mathematics and Computing | ISSN-L `1734-0090` | <https://link.springer.com/journal/12190/aims-and-scope> | Conditional only: current proof-led analysis lacks a demonstrated computational or scientific-problem component. |
| Zeitschrift fuer angewandte Mathematik und Physik | ISSN-L `0044-2275` | <https://link.springer.com/journal/33/aims-and-scope> | Excluded at present: the publisher scope is mechanics/physics led and the R7 paper has no proved bridge to those fields. |

The accessible Springer pages establish current publisher-described topical
scope only.  They are not ranking providers and contain no Q1--Q4 result.

## Public ranking-provider probe

SCImago Journal Rank (SJR) is a public source that presents category-specific
quartiles, so it was probed as a possible reproducible source.  The following
direct journal-search requests were made with
`curl -L --max-time 30 -sS -D headers URL -o body` on 2026-09-14:

| journal | requested SJR URL | HTTP result actually returned | fields available from response |
| --- | --- | --- | --- |
| Acta Applicandae Mathematicae | <https://www.scimagojr.com/journalsearch.php?q=23842&tip=sid&clean=0> | `HTTP/2 403`, `cf-mitigated: challenge` | No journal data, edition/year, category, rank, or quartile. |
| Journal of Applied Mathematics and Computing | <https://www.scimagojr.com/journalsearch.php?q=21100809958&tip=sid&clean=0> | `HTTP/2 403`, `cf-mitigated: challenge` | No journal data, edition/year, category, rank, or quartile. |
| Zeitschrift fuer angewandte Mathematik und Physik | <https://www.scimagojr.com/journalsearch.php?q=18351&tip=sid&clean=0> | `HTTP/2 403`, `cf-mitigated: challenge` | No journal data, edition/year, category, rank, or quartile. |

Each response was an HTML page titled “Just a moment...” containing
“Enable JavaScript and cookies to continue”, rather than an SJR journal
record.  The response headers report Cloudflare's challenge mitigation.  This
is reproducible evidence of access failure, not evidence about any journal's
quartile.

OpenAlex source records were also accessible by the three ISSN-L values, but
they return bibliographic identity, topical labels, citation statistics, and
works counts.  OpenAlex does not return an SJR/Scopus/JCR category quartile,
so those records cannot fill this gate.

## Exact missing inputs and gate outcome

| needed input | R7 | R4 | disposition |
| --- | --- | --- | --- |
| selected journal | three scope-screened possibilities, no selection | absent | open |
| required ranking provider | absent from controlling TODOs | absent from controlling TODOs | open |
| edition/year and subject category | absent; cannot be inferred from publisher scope | absent | open |
| accessible provider record containing the quartile | SJR web requests blocked by a challenge | not attempted because there is no title | blocked for the current SJR retrieval route / open for another specified provider |
| exact completed-manuscript scope match | only conditional desk-fit analysis | impossible before shortlist | open |

The correct present status for both R7 and R4 is therefore
**`priority_unverified`; neither has a verified Q2 journal-fit gate and
neither is `submission_ready`**.  No Q2 label is licensed by this audit.

## Next reproducible action

At target-selection time, obtain an institution-authorized export or
screen-record from the named provider for its current edition, retain the
journal title/ISSN, category and quartile in the repository, and compare the
completed manuscript against the publisher's stated scope.  If the resulting
category is not Q2, or the scope match is weak, record that target as
`retired` or `narrowed` rather than carrying it into submission materials.
