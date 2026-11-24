# Ievlev source recovery and bibliographic correction (2026-09-13)

Status: **historical access failures; superseded for theorem verification by
the recovered v1 primary artifact in
`G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`.**

## Actual retrieval

Independent endpoint requests used curl with connection limits of 10–15
seconds and total limits of 25–40 seconds, without retry loops. Request
headers, curl exit codes, HTTP statuses, response bodies where received, and
SHA-256 hashes are retained in
`output/ievlev_primary_20260913/manifest.json` and its sibling files.

| Endpoint | HTTP / curl exit | Result |
|---|---|---|
| `https://arxiv.org/abs/2608.02626` | 000 / 35 | connection reset; no source body |
| `https://arxiv.org/html/2608.02626` | 000 / 35 | connection reset; no source body |
| `https://arxiv.org/pdf/2608.02626` | 000 / 35 | connection reset; no PDF |
| `https://export.arxiv.org/api/query?id_list=2608.02626` | 000 / 35 | connection reset |
| `https://export.arxiv.org/pdf/2608.02626` | 000 / 35 | connection reset |
| `https://ar5iv.labs.arxiv.org/html/2608.02626` | 000 / 35 | connection reset |
| `http://arxiv.org/abs/2608.02626` | 000 / 28 | connection timeout |
| `https://r.jina.ai/https://arxiv.org/abs/2608.02626` | 000 / 28 | connection timeout |
| Semantic Scholar exact arXiv-ID lookup | 200 / 0 | title and author recovered |
| OpenAlex title search | 200 / 0 | exact-title records, arXiv-ID links and indexed abstract recovered |
| Crossref title search | 200 / 0 | first three results unrelated; no conclusion about existence |
| `https://content.openalex.org/works/W7197053760.pdf` | 401 / 0 | API key required; response is JSON, not a PDF |
| `https://content.openalex.org/works/W7197053760.grobid-xml` | 401 / 0 | API key required; no theorem text |

## Verified secondary metadata

Exact lookup:
`https://api.semanticscholar.org/graph/v1/paper/ARXIV:2608.02626?fields=title,authors,url,openAccessPdf`.
The saved JSON reports:

- Title: *Laplace Asymptotics near Stratified Minimum Sets*.
- Author: **Pavel Ievlev**.
- Paper ID: `01aaa1f54c1501b36e5512c02a1116c40e298c12`.
- No `openAccessPdf` URL.
- Response SHA-256:
  `1014f6e9cf9331fa8e9ea90069bbde40f287b9c5b3fbe0944753141959434588`.

OpenAlex returned two matching records, `W7197053760` and `W7172516875`,
both naming Pavel Ievlev and linking `2608.02626` through the arXiv OAI or
DOI identifier. Saved response SHA-256:
`659cb37ce7bdd0ed9325c2a7e555b09962a4a212b8a3d01e0bf881e1130adb1b`.
The indexed abstract is reconstructed in
`output/ievlev_primary_20260913/openalex_abstract.txt`. It describes a compact
minimum set and supplied adapted normal-cell disintegration, but is not the
paper's full theorem statement.

Thus the ID/title association has corroborating secondary evidence; it is
not established to be a mismatched ID. The old audit's **V. Ievlev** conflicts
with both recovered services and should be corrected to **Pavel Ievlev** with
this provenance. No primary PDF hash is available. The hashes above identify
metadata responses, not a paper or proof.

## Consequence for prior claims

`todo/G1_IEVLEV_THEOREM_AUDIT_20260912.md` and the theorem-number matrix
state that Assumptions 2.1/2.3 and Theorem 3.23 were checked in an earlier
pass. This run recovered no artifact that independently substantiates those
numbers or exact assumptions. They remain historical claims requiring a
primary-text replay; the indexed abstract cannot upgrade them to a verified
theorem-level comparator. Nor can the scalar-versus-posterior implication be
settled from that abstract alone. G1 remains open.

The existing ledger and matrices are unchanged by this recovery attempt.

## Direct primary-text replay (2026-09-14)

The following bounded, independent replay again produced no readable primary
text. Each request used `curl -L --connect-timeout 10 --max-time 35` and was
made once, without a retry loop:

| Endpoint | result | usable theorem text |
| --- | --- | --- |
| `https://arxiv.org/pdf/2608.02626` | curl exit 35, `Recv failure: Connection reset by peer` | no |
| `https://export.arxiv.org/pdf/2608.02626` | curl exit 35, connection reset | no |
| `https://arxiv.org/e-print/2608.02626` | curl exit 35, connection reset | no |
| `https://ar5iv.labs.arxiv.org/html/2608.02626` | curl exit 35, connection reset | no |
| `https://r.jina.ai/http://arxiv.org/abs/2608.02626` | curl exit 28, connect timeout | no |
| `https://browse.arxiv.org/pdf/2608.02626` | curl exit 6, host unresolved | no |

`arxiv-vanity.com/papers/2608.02626/` redirected but the followed request
also ended with curl exit 35 before transferring content. No response body,
PDF, TeX source, or theorem page was saved by this replay. It therefore does
not alter the only defensible source status: title, ID, and author remain
secondarily corroborated, while Assumptions 2.1/2.3 and Theorem 3.23 remain
unverified from primary text. This is an access boundary, not evidence for
either inclusion or non-inclusion.

## Superseding versioned recovery (2026-09-14)

The versioned arXiv PDF, HTML, source archive, and OAI metadata endpoint all
subsequently returned readable artifacts for `2608.02626v1`. The PDF is 59
pages and its SHA-256 is
`5f67a4cf946c9e4f2fcdf81e80d1829e483887d69127fbdef12ec82bd0789db7`.
`G1_IEVLEV_PRIMARY_RECOVERY_20260914.md` records the source hashes, printed
pages, and a fresh audit of Assumptions 2.1/2.3 and Theorem 3.23. The failed
unversioned requests above remain historical retrieval evidence only.
