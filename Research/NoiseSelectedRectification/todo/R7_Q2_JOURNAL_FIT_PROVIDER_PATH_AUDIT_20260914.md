# R7 Q2 journal-fit provider path audit (2026-09-14)

## Decision and exact status

**Decision date:** 2026-09-14.

**Scope decision:** `Mediterranean Journal of Mathematics` (MedJM; print
ISSN `1660-5446`, eISSN `1660-5454`, Scopus source ID `145249`) is an
additional **scope-admissible, rank-unverified** R7 candidate. Its public
publisher scope accepts significant original results across mathematics and
asks for medium-length papers, generally at most 20 printed pages. That is
a materially closer desk fit to the present proof-led eleven-A4-page exact
asymptotic manuscript than the application-facing conditional candidates in
`R7_Q2_JOURNAL_FIT_20260914.md`.

**Ranking decision:** no current Q2 classification is verified. The selected
provider path is **SCImago Journal Rank (SJR), target 2025 edition, with the
exact mathematics category displayed on that source record**. SJR
is chosen here because it is the publicly identified provider which reports
category-specific journal quartiles; the provider record, category, edition,
and displayed quartile have not been recovered. This specifies a check path,
not a Q2 assertion.

The required release state remains `priority_unverified`, not
`submission_ready`.

## Manuscript-to-scope comparison

The candidate comparison is to the active source
`manuscript/r2_beta_phase/log_tail_main.tex` (eleven A4 pages in the current
local replay). Its theorem is a self-contained exact two-dimensional
Gaussian small-noise/log-tail analysis with normalized and total-variation
limits. It does not assert a general noncompact-fibre theorem, a numerical
method, or a physical-model application.

| publisher statement actually recovered | consequence for R7 |
| --- | --- |
| The MedJM Aims and scope page says it publishes original high-quality peer-reviewed papers with significant results in the main contemporary research areas. | A rigorous, narrowly scoped asymptotic theorem can be evaluated as a mathematics contribution; it need not be rhetorically recast as mechanics or computation. |
| The same page says submissions should be medium length, generally no more than 20 printed pages, and appeal to a broad mathematical audience. | The present eleven-A4-page local draft is plausibly within the stated length direction, but must be compiled in the selected publisher format before making a compliance claim. The introduction must explain the theorem's mathematical interest beyond a one-off integral. |

This is publisher topical/format evidence only. It does not establish an
editorial decision, review speed, acceptance probability, indexing coverage,
or quartile.

## Reproducible source identity and scope evidence

Run on 2026-09-14 from the repository root:

```sh
curl -L --max-time 30 -sS \
  'https://api.elsevier.com/content/serial/title/issn/1660-5446?httpAccept=application%2Fjson'
curl -L --max-time 30 -sS \
  'https://link.springer.com/journal/9/aims-and-scope'
```

The first, readable Elsevier endpoint returned the title, print/eISSN values,
and this Scopus record locator:

```text
https://www.scopus.com/source/sourceInfo.url?sourceId=145249
```

The second, readable Springer page is the publisher's `Aims and scope` page.
At the `div#aimsAndScope` locator it states the two scope/length passages
used above. The stable URLs are:

* <https://link.springer.com/journal/9/aims-and-scope>
* <https://api.elsevier.com/content/serial/title/issn/1660-5446?httpAccept=application%2Fjson>
* <https://www.scopus.com/source/sourceInfo.url?sourceId=145249>

## Q2-provider check and access boundary

The required provider record is the following exact SJR request, where the
SJR `q` value is the Scopus source ID recovered above:

```text
https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0
```

On 2026-09-14 both a direct request and a real browser request were made:

```sh
curl -L --max-time 30 -sS -D headers \
  'https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0' -o body
bash "$HOME/.codex/skills/playwright/scripts/playwright_cli.sh" open \
  'https://www.scimagojr.com/journalsearch.php?q=145249&tip=sid&clean=0' --headed
bash "$HOME/.codex/skills/playwright/scripts/playwright_cli.sh" snapshot
```

For MedJM itself, the direct request returned HTTP `403` with
`cf-mitigated: challenge`; the headed browser returned HTTP `403`, title
`Just a moment...`, and visible text `Performing security verification`.
Consequently, no readable SJR record was available in this environment to
identify its 2025 category or quartile. The response must never be treated as
Q2, non-Q2, inclusion, or exclusion evidence.

A fresh independent replay at 13:57 UTC on 2026-09-14 reproduced that
boundary. `curl` returned HTTP `403`, `cf-mitigated: challenge`, and an HTML
title `Just a moment...`; a headed Playwright browser opened the exact source
ID URL with HTTP `403`, title `Just a moment...`, and snapshot text
`Performing security verification` (Cloudflare Ray ID `a3afe71a4a6ef210`).
The browser did not expose a title/ISSN record, edition, category, rank, or
quartile. This confirms an access failure for this provider route only and
does not add a ranking result.

The earlier audit used an incorrect SJR/Scopus identifier for Acta
Applicandae Mathematicae (`23842`). The readable Elsevier serial endpoint
identifies its Scopus source locator as `24099`; this correction shows why
rank claims must be tied to provider-returned identity data rather than a
search guess. It does not change Acta's unverified ranking status.

## Required closing artifact and route decision

Before MedJM can become a submission target, retain in this repository a
dated, readable SJR 2025 source-record export or screen capture containing:

1. the title/ISSN or source ID `145249`;
2. the provider edition/year;
3. the exact displayed mathematics subject category; and
4. the displayed quartile in that category.

Only a displayed `Q2` result for that exact record satisfies this audit's
ranking predicate. A different category, different provider edition, or an
unreadable page requires a fresh named record and leaves the result
unverified. If the recovered category/quartile is unsuitable, retire MedJM
that day and do not infer its status from other databases or prior years.

**Next decision date:** 2026-09-20, at final journal assembly, or immediately
when an authorized readable provider record becomes available. In the
absence of that artifact, this candidate remains scope-admissible but cannot
clear the Q2 journal-fit gate.

## Claim boundary

This audit introduces one publisher-scope candidate and one fully specified
ranking lookup. It establishes neither a Q2 classification nor a priority,
originality, acceptance, submission, or general mathematical claim. It does
not supersede the proof, primary-source comparison, independent-audit,
reproducibility, or release gates in
`13_q2_one_week_high_originality_submission_directive_20260914.md`.
