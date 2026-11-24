# R7 Athreya--Hwang 2010 primary-comparator audit

Status: **`source_limited` at theorem level; `priority_unverified`.**  This
record establishes an access boundary for one targeted Hwang-citation lead. It
does not establish inclusion, non-inclusion, novelty, Q2 suitability, or
submission readiness.

## Target and comparison standard

The target is K. B. Athreya and Chii-Ruey Hwang, *Gibbs measures
asymptotics*, *Sankhya A* **72**(1) (2010), 191--207, DOI
[`10.1007/s13171-010-0006-5`](https://doi.org/10.1007/s13171-010-0006-5).
Crossref's DOI record, recovered on 2026-09-15, identifies that title,
authors, journal, volume, issue, pages, and the publisher PDF locator.  Its
SHA-256 is

```text
e5c4a0a8ab214ae7b1b5d7b6efe6b90ea715260c200018261ee7cb86c9e787d9
```

The active R7 object is the fixed explicit Gaussian exponential tilt in
`manuscript/r2_beta_phase/log_tail_main.tex`: its attained likelihood-zero set
is the noncompact line `R x {0}`, its normal coefficient decays to zero along
that line, and its conclusion includes explicit normalizer/sign asymptotics
and an escape-coordinate plus residual-coordinate total-variation law.

A theorem-level comparison would require readable source pages giving an
actual Gibbs law, its ambient-space and minimum/tail hypotheses, and the
conclusion.  It would then be tested as follows:

| Key | Required R7 feature |
| --- | --- |
| P | A normalized small-temperature probability law. |
| U | An attained noncompact minimum fibre, or permitted mass escape along one. |
| N | Normal coercivity permitted to deteriorate only at infinity. |
| S | An escaped-coordinate law, especially total variation. |

## Bounded recovery replay

All requests below were run on 2026-09-15 using `curl -L -A 'Mozilla/5.0'`.
`file`, byte counts, and PDF utilities were run before treating a response as
article text.

| Route | Exact locator and retained response | Result |
| --- | --- | --- |
| Springer PDF | `https://link.springer.com/content/pdf/10.1007/s13171-010-0006-5.pdf`; 3,038-byte response, SHA-256 `32ed63159c77e21ee19ca1b9aa3213ccf0218eb59539560b132a8e68ef0e18ea` | `file` reports UTF-8 HTML, not PDF. The response title is `Client Challenge`; the HTTP `content-type` is `text/html; charset=utf-8`. `pdfinfo` rejects it as not a PDF. |
| Springer full text | `https://link.springer.com/article/10.1007/s13171-010-0006-5/fulltext.html`; 3,038-byte response with the same SHA-256 | It is the same client-challenge HTML, not readable article text or theorem pages. |
| DOI resolution | `https://doi.org/10.1007/s13171-010-0006-5`; 3,038-byte response with the same SHA-256 | DOI resolution ends at the same Springer challenge rather than an article page or PDF. |
| Author institution repository | `https://ir.sinica.edu.tw/handle/201000000A/35345`; 26,417-byte HTML, SHA-256 `6662cce1892072f06d9824527a12d1819a300d1896be0dd7c87350567e515e48` | The Academia Sinica record confirms the target authors, date, journal, volume, and pages, but contains no bitstream/download link. Its page says DSpace items are copyright protected unless otherwise indicated. |
| CORE indexed PDF path | `https://core.ac.uk/download/pdf/291493591.pdf` | The redirect goes to `https://fileserver-az.core.ac.uk/download/pdf/291493591.pdf`, which returned HTTP 404 with an empty body. No PDF was recovered. |

The public search result snippets that mention a ``single well'' or describe
the article's topic were deliberately not used as theorem evidence.  A search
snippet and bibliographic metadata cannot establish the source's quantifiers,
compactness/tightness conditions, regularity hypotheses, or its exact mode of
convergence.

## Theorem-level disposition

No lawful readable author manuscript, repository preprint, publisher PDF, or
theorem/equation page was recovered in this bounded replay.  Therefore every
feature comparison is indeterminate:

| R7 key | Source-text evidence required | Current decision |
| --- | --- | --- |
| P | Displayed Gibbs definition and a stated convergence theorem | `unread`; no inclusion or exclusion. |
| U | Stated minimum-set and tail/compactness hypotheses | `unread`; no inclusion or exclusion. |
| N | A theorem hypothesis controlling normal curvature/coercivity at infinity | `unread`; no inclusion or exclusion. |
| S | Stated limit variable and metric, including any total-variation assertion | `unread`; no inclusion or exclusion. |

This source may not be cited as covering or excluding R7.  Its bibliographic
relationship to Hwang (1980) is a discovery lead only, not a mathematical
comparison.

## Next lawful route

The unauthenticated public-web recovery route is retired as `source_limited`.
The next route is authenticated Springer access through an institutional
subscription, author-supplied accepted manuscript, or library
document-delivery for *Sankhya A* **72**(1), 191--207.  On recovery, retain a
file hash and access date; read the relevant pages; transcribe actual theorem
and equation locators; then perform the P/U/N/S comparison above.  Until then
R7 remains `priority_unverified`.

## Workflow record

* **Finite blueprint:** recover theorem pages before deciding a comparator
  relation.
* **Atomic evidence:** distinguish the publisher challenge, repository
  metadata, and broken indexed download from a readable article.
* **Adversarial check:** do not infer a theorem from title, abstract, or search
  snippets.
* **Disposition:** `source_limited`; no manuscript, ledger, matrix, or
  priority claim changed.
