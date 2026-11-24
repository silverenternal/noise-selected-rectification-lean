# R7 Hwang 1980 independent archive-recovery audit

Status: **no readable primary PDF was recovered in this independent bounded
retry.**  This is an access record only.  It neither supplies a theorem/page
comparison nor supports a non-inclusion, novelty, priority, or submission
claim for R7.

## Target and comparison prerequisite

The target is Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence
of Probability Measures*, *The Annals of Probability* **8**(6) (1980),
1177--1182, DOI
[10.1214/aop/1176994579](https://doi.org/10.1214/aop/1176994579).

The required R7 comparison target is the exact-family theorem
`thm:log-tail` in `manuscript/r2_beta_phase/log_tail_section.tex:17-56`.
It includes a noncompact zero fibre, loss of the normal coefficient only at
infinity, three tail-exponent regimes, and total-variation limits after
escape-dependent normalization.  A comparison requires readable Hwang
printed theorem statements and page locators.  Bibliographic metadata and an
abstract do not meet that prerequisite.

## Independent source checks

All requests below were made on 2026-09-14 with `curl -L`, a Mozilla user
agent, a 15-second connection timeout, and a 45--60-second total timeout.
Each alleged PDF was checked by `file` and by inspecting its first eight
bytes.  None began with `%PDF-`.

| source / route | result | retained response check |
| --- | --- | --- |
| Crossref `https://api.crossref.org/works/10.1214/aop/1176994579` | Identifies the author, title, journal, date, and the legacy Project Euclid download URL.  It exposes no alternate archive or author copy. | JSON, 1,845 bytes, SHA-256 `b7b19cc069a6116f0c89fe49002d6f7cd12c734eb0195b95bcb211e6ee5d159e`. |
| OpenAlex work record | Its two locations are the Project Euclid published-version URL and a Project Euclid OAI record.  It says no repository has full text. | JSON, 12,609 bytes; `any_repository_has_fulltext: false`. |
| Unpaywall v2 | Its only OA location is the same Project Euclid publisher PDF; no repository institution or alternate PDF is listed. | JSON, 2,717 bytes, SHA-256 `564e48c0e8bb459c5dc91ab1f5caa9e911b4728874ab83733bab4026e7953dbc`. |
| Semantic Scholar Graph API | Its `openAccessPdf` field is the same Project Euclid publisher URL. | JSON, 652 bytes, SHA-256 `77eb17abefe486fc4b673fbafccdf9290f8a344549bceb4aebfe506b62516f39`. |
| Internet Archive advanced search for title and author | `response.numFound` is zero. | JSON, 311 bytes, SHA-256 `e9958fffc5f05b4e5be3fc4a542b58965698d91da03a49428a25b8764550c358`. |
| Project Euclid OAI record route | Returned a 1,052-byte HTML Incapsula response rather than OAI XML or article text. | SHA-256 `8ba2e650d928fab9457d65467731ddbba97812ad31bfce428c64fc57d4d0e6e8`. |
| Project Euclid `.short` route | Returned a 1,055-byte HTML Incapsula response. | SHA-256 `8ab35d7c45ca885d33256123d97947de2c38f41657cfa12ae137c0c8743ff88c`. |
| Project Euclid legacy `https://projecteuclid.org/euclid.aop/1176994579.pdf` | Returned 1,055 bytes of HTML, beginning `<html st`; HTTP response says `content-type: text/html`. | SHA-256 `41c2b13debab7f2cb7c213275b0324228cec0cb7da5891bd29a38d326627c6f9`. |
| JSTOR stable record `https://www.jstor.org/stable/2243019` and its conventional PDF route `https://www.jstor.org/stable/pdf/2243019.pdf` | Both returned the identical 3,038-byte HTML access page, with `content-type: text/html; charset=utf-8`; the supposed PDF also begins `<!DOCTYP`. | SHA-256 `32ed63159c77e21ee19ca1b9aa3213ccf0218eb59539560b132a8e68ef0e18ea`. |

The JSTOR result establishes a legitimate library catalogue/hosting locator,
but not readable article access from this environment.  The index results
also do not identify an author-hosted manuscript or an open repository copy.

## Reproduction commands

```sh
curl -L -A 'Mozilla/5.0' \
  'https://api.openalex.org/works/https://doi.org/10.1214/aop/1176994579'
curl -L -A 'Mozilla/5.0' \
  'https://api.unpaywall.org/v2/10.1214/aop/1176994579?email=research%40example.org'
curl -L -A 'Mozilla/5.0' \
  'https://archive.org/advancedsearch.php?q=title%3A%28Laplace%27s+Method+Revisited%29+AND+creator%3A%28Hwang%29&fl%5B%5D=identifier,title,creator,year,publicdate&rows=50&page=1&output=json'
curl -L -A 'Mozilla/5.0' -o /tmp/hwang_jstor.pdf \
  'https://www.jstor.org/stable/pdf/2243019.pdf'
file /tmp/hwang_jstor.pdf
head -c 8 /tmp/hwang_jstor.pdf | xxd
```

## Boundary and next atomic action

No page of Hwang's paper, and therefore no Hwang theorem number, hypothesis,
or conclusion, was recovered.  It is consequently unknown from this audit
whether Hwang's results include, exclude, or overlap the R7 theorem.  The
only valid next action is legitimate access through a library or an
author/archive copy, followed by verification of PDF magic bytes, hash,
six-page identity, full reading, and a printed-page feature comparison.
