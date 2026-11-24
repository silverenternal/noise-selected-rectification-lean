# R7 Hwang 1980 primary-text retrieval boundary

Status: **no verified readable primary PDF was retained in this bounded
recovery retry.** This note records retrieval facts only. It contains no
theorem-level comparison, non-inclusion finding, priority claim, or inference
from the absence of a readable copy.

## Target source

Chii-Ruey Hwang, *Laplace's Method Revisited: Weak Convergence of Probability
Measures*, *The Annals of Probability* **8**(6) (1980), 1177--1182, DOI
<https://doi.org/10.1214/aop/1176994579>.

Stable source locators identified from the publisher metadata are:

- Legacy PDF route:
  <https://projecteuclid.org/download/pdf_1/euclid.aop/1176994579>
- Current publisher PDF route:
  <https://projecteuclid.org/journals/annals-of-probability/volume-8/issue-6/Laplaces-Method-Revisited-Weak-Convergence-of-Probability-Measures/10.1214/aop/1176994579.pdf>
- Persistent article route:
  <http://projecteuclid.org/euclid.aop/1176994579>
- Publisher metadata/abstract route, recovered through a Wayback response:
  <https://web.archive.org/web/20100101000000id_/http://projecteuclid.org/euclid.aop/1176994579>

The recovered publisher metadata identifies the article, DOI, author, and
printed pages 1177--1182, describes the subject as weak convergence of
probability measures, and advertises an open-access PDF. It is bibliographic
and abstract-level material, not a replacement for the six printed article
pages.

## Reproducible retrieval log

All commands below were run on 2026-09-14 from the R7 workspace.

```sh
curl --http1.1 -L --silent --show-error \
  -A 'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/120 Safari/537.36' \
  'https://projecteuclid.org/download/pdf_1/euclid.aop/1176994579' \
  -o /tmp/r7_hwang_attempt.body
file /tmp/r7_hwang_attempt.body
head -c 16 /tmp/r7_hwang_attempt.body | xxd
```

Repeated direct requests, including cache-busting query variants and the
current PDF route, returned a 6,183-byte HTML access/challenge body rather
than `%PDF-` bytes. One retained example has SHA-256
`01982f70710a2798899eb92387997cdb45d0e14b19cb6fa6e7fc5d6ffd813b01`.
`file` identifies it as HTML and its first bytes are `<!DOCTYPE html>`.

The legacy URL was also opened through a real Chromium session using the
Playwright CLI. It redirected to

```text
https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2Faop%2F1176994579&isResultClick=False
```

and Chromium displayed its internal PDF-viewer wrapper. The recorded network
entries were a `302` from the legacy URL and a `200` on that redirected URL.
Exporting the browser-visible response through the CLI produced a 13,367-byte
HTML wrapper, SHA-256
`e7994881242d98803707ac14fe88f0b10eff0b17b7c85c82b596dc43e7bc8eee`,
whose embedded PDF plugin points at an internal `chrome-extension://` URL.
It is not the article PDF. No browser download artifact with PDF magic bytes
was produced.

The Wayback CDX query for the legacy download path returned `[]`. Timestamped
Wayback requests returned archived publisher HTML/metadata (27,834--29,777
bytes), not article-PDF bytes.

## R7 comparison boundary

Hwang is a close bibliographic candidate because it concerns Laplace-weighted
probability measures and weak convergence. However, this retry did not recover
the primary theorem statements, their hypotheses, or their printed page
locations. In particular, this record does **not** determine whether the
relevant theorem permits a noncompact minimizer set, loss of normal coercivity
at infinity, escaping mass, or an R7-type total-variation conclusion.

No Hwang theorem should be cited as including or excluding the R7 log-tail
result until a copy with verified PDF bytes is read. The next bounded action is
to obtain the six-page article through a legitimate library, author, or archive
route, verify `%PDF-` bytes and a hash, and then perform a printed-page
theorem comparison.
