# G1 Minea--Păltănea source-fetch audit (2026-09-12)

> Superseded on 2026-09-13: the actual 14-page publisher PDF was recovered
> from the Internet Archive under the historical `ssmr.ro` URL. See
> [primary recovery and theorem audit](G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md)
> for saved PDF/text, hashes, C0/C1 and Theorems 1-3. The failures below are
> historical fetch evidence, not the current primary-source availability state.

The comparator matrix identifies Minea--Păltănea (2015), *Laplace's method
for the case of a countably infinite set of global maximum points*, Theorem 1,
with source URL `https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf`.

A fresh PDF fetch was attempted from the repository environment on 2026-09-12
with `curl -L --fail --connect-timeout 10 --max-time 60`. It failed with exit
code 28 (`Connection timed out after 10001 milliseconds`). On the subsequent
audit, HTTP, HTTPS, and `www` HTTPS variants were also tried with short
timeouts; all returned exit code 28. No local source hash is therefore
asserted.

An arXiv API title search on the same date returned no matching entry, and a
Crossref title search produced no matching record for this article. No
alternate preprint source was found.

The repository theorem-number matrix remains the current indirect locator: it
records a compact-interval, countable ordered isolated-maxima scalar Laplace
framework with nondegenerate second derivatives, possible endpoint residual
term, and coefficient/summability hypotheses. That indirect record is enough
to retain the existing negative comparator screen, but it is not a fresh
primary-source audit.

## Historical status consequence (superseded)

At the time of this 2026-09-12 record, this row was **blocked (source fetch)**,
not passed. The matrix's four-way
non-implication screen remains provisional until the primary theorem text can
be fetched and checked directly. No novelty or retirement conclusion is drawn
from the failed fetch.

## Retry record (2026-09-12 20:07 HKT)

A second reproducible fetch sweep was run from the repository environment. The
three publisher URL variants (`https://rms...`, `http://rms...`, and
`https://www.rms...`) were each attempted with `curl -L -A 'Mozilla/5.0'
--connect-timeout 15 --max-time 45`; the HTTPS and `www` requests exited 28
(`Connection timed out after 15001 milliseconds`), while the HTTP request
returned no response body/headers (curl process did not produce a source file).
No publisher PDF bytes were obtained, so no source hash is asserted.

Discovery endpoints reachable during the sweep do not provide the primary text:

* Crossref API request (exit 0, response SHA-256
  `44f99274a0f04797eac651a4783f1e15b096060050973384d3e6d0cdb60ba55f`) returned
  unrelated title matches and no Minea--Păltănea record.
* OpenAlex title search (exit 0, response SHA-256
  `4c53fbf07fa06c2d91532df31cbd404b1cd09a6e498d89e6af87fa9a7f102c5a`) returned
  zero results for the exact title query.
* Semantic Scholar search returned HTTP 429 (response SHA-256
  `65ab993d12c5c2cc9b68e6da2bb79b326930283e520363ffcdc145f88cd5a148`), hence
  no bibliographic or PDF claim is made.
* `export.arxiv.org` query returned `Rate exceeded` (SHA-256
  `467622e2f17f01d302d6c790b13078569f17d71cd83910558535019a594e07c1`), with no
  article text.
* DuckDuckGo HTML discovery found a ResearchGate landing page for publication
  `279319190`; fetching that page succeeded (HTTP 200, 21116 bytes, SHA-256
  `a12135b467cebd39f00c930e17159aa4ef89d0b55aa6eddc26475415b7cd8472`), but it
  contains no downloadable PDF URL or primary theorem text (landing page only).

These retries strengthen reproducibility of the historical source-fetch blocker;
at that time the status was **blocked (source fetch)**. The indirect theorem-number matrix
must remain provisional; no theorem-level conclusion is promoted.

## Bounded retry record (2026-09-12 20:12 HKT)

A further short sweep used `--connect-timeout 3 --max-time 8` in parallel. The
publisher HTTPS URL again timed out (curl exit 28 after 3001 ms); the HTTP
variant produced no response and timed out (exit 28 after 8001 ms). A guessed
alternate host failed DNS resolution (exit 6), so it is not treated as a
source. OpenAlex discovery was reachable (exit 0), but the broad title search
returned 205 unrelated works and no verified Minea--Păltănea record. The raw
discovery response is retained at `/tmp/mp4.html` with SHA-256
`d7210f153e5c01cb4d987b1d09a970587167c97795c7d1726ad3fb13dc3d192a`.

No primary-source bytes or theorem text were obtained in that historical retry;
the then-current status was **blocked (source fetch)**. This retry used bounded timeouts and does not add
any theorem-level claim.

## Recovered archive artefact (2026-09-13)

The previously missing primary artefact is now present in the repository at
`output/pdf/minea_paltanea_2015.pdf`.  Its SHA-256 is
`2bce802a24c2a5846c574aa0d09080495867fe99b60f24091428b45660dcf785` and the
extracted UTF-8 text is retained at `output/pdf/minea_paltanea_2015.txt` (SHA-256
`51c68e5eaee4e56530097276b0c046715540591ad5d0531dff946dfe1665c049`).  The
archive CDX record is retained at
`output/pdf/minea_paltanea_2015_archive_cdx.json`; it records HTTP 200 for
`http://ssmr.ro/bulletin/pdf/58-1/articol_7.pdf` at timestamp `20160908174523`,
with digest `NTPJ6RC2CD2XC2FMHGRGRUTF7ZZFO6G2`.  A stable replay locator is
<https://web.archive.org/web/20160908174523/http://ssmr.ro/bulletin/pdf/58-1/articol_7.pdf>.

Direct inspection of the recovered text verifies the bibliographic header
(Bulletin mathématique de la Société des Sciences Mathématiques de Roumanie,
Tome 58(106), no. 1 (2015), pp. 81--94) and Theorem 1 on pp. 83--84.  Under
conditions C0 (compact interval, strictly increasing countable interior maxima
accumulating at the endpoint, local C2 monotonicity and negative second
derivatives), Theorem 1 says that a finite limit of `sqrt(lambda) I_lambda`
implies convergence of the positive coefficient series, existence of every
fixed endpoint-tail limit, and the expansion with a possible nonnegative
endpoint residual `B f(b)`; the converse assumes coefficient summability plus
the stated endpoint-tail limsup/liminf condition.  This is a theorem-level
source check, while it remains only a scalar comparator for NSR-S.

The source-fetch sub-blocker is therefore resolved.  The comparator gate must
still not be marked passed: intrinsic `G_q` versus summable-atlas separation
and the remaining G1 obligations are independent open items.

## Bounded retry record (2026-09-12, latest session)

A final direct publisher fetch using `curl -L --fail --connect-timeout 3
--max-time 8 -A 'Mozilla/5.0'` again exited 28 after 3001 ms. No PDF bytes
were obtained and no source hash is asserted. The theorem-level comparator row
therefore remains blocked (source fetch); this is an external-state blocker,
not evidence against the cited theorem.

**Superseded by the 2026-09-13 recovery above:** the current status of this
fetch audit is **source recovered / verified**, with hashes and archive locator
recorded above.  This historical retry paragraph is retained solely as a
reproducibility record.
