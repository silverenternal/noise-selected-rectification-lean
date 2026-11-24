# R7 Athreya--Hwang public abstract replay (2026-09-23)

**Status:** `source_limited` at theorem level; no comparator verdict changes.
This replay records a changed public publisher response since the 2026-09-15
challenge, but the response exposes only metadata and the abstract, not the
article's theorem text.  It does not establish inclusion, non-inclusion,
priority, originality, firstness, Q2 suitability, or submission readiness.

## Target and source

Target comparator: K. B. Athreya and Chii-Ruey Hwang, *Gibbs measures
asymptotics*, *Sankhya A* **72**(1) (2010), 191--207, DOI
[10.1007/s13171-010-0006-5](https://doi.org/10.1007/s13171-010-0006-5).
The R7 target remains the exact Gaussian family with a noncompact zero line,
coercivity decaying only at infinity, and its stated escape-coordinate TV
conclusions.

## Reproducible access replay

At **2026-09-23 23:35 HKT**, the following two publisher routes both redirected
to the same 260,144-byte public article HTML:

```sh
curl -L --max-time 90 -A 'Mozilla/5.0' -sS \
  'https://link.springer.com/content/pdf/10.1007/s13171-010-0006-5.pdf' \
  -o /tmp/athreya_pdf_route_20260923.html
curl -L --max-time 90 -A 'Mozilla/5.0' -sS \
  'https://link.springer.com/article/10.1007/s13171-010-0006-5' \
  -o /tmp/athreya_article_route_20260923.html
file /tmp/athreya_pdf_route_20260923.html
sha256sum /tmp/athreya_pdf_route_20260923.html \
  /tmp/athreya_article_route_20260923.html
```

| Route | HTTP transition | Returned object | SHA-256 | Disposition |
| --- | --- | --- | --- | --- |
| `content/pdf/...pdf` | HTTP 303 then HTTP 200 | 260,144-byte UTF-8 article HTML, not PDF | `a40f33a7fca87ca628aec1689df9648f9ece83d2bc64dd6686827c57f2b94f0d` | no theorem page |
| `article/...` | HTTP 303 then HTTP 200 | 260,144-byte UTF-8 article HTML, not full article text | `b600c613c4bc182abbc5ecdcded38f347acaed61dffa6210f387eba05091cb79` | no theorem page |
| Crossref API `works/10.1007/s13171-010-0006-5` | HTTP 200 | 5,485-byte bibliographic JSON | `732630788a600b236a426cd2e3e7ad380fd2dee18224aabc86989d8d9a958378` | metadata only |

The returned publisher HTML declares `hasAccess: NoAccess` and `Full HTML: N`.
Its visible article body is an abstract, with no displayed theorem/proof pages.
It is therefore materially better bibliographic access than the former client
challenge but still not a lawful readable primary theorem source.

## What the public abstract says, and what it cannot prove

The publisher abstract defines the Gibbs measure \(\mu_{H,T}\), describes a
single-well result under a unique minimizer and Hölder continuity, and says it
is extended to finitely many minima and outlined for \(\mathbb R^n\).  This is
useful discovery context only.  An abstract cannot establish the complete
quantifiers, tail/compactness hypotheses, scope of the extension, or exact
mode of convergence of the paper's theorems.  In particular it cannot be
used to decide whether a theorem admits a noncompact minimum fibre, coercivity
loss at infinity, or an escape-coordinate total-variation conclusion.

Thus no P/U/N/S feature is promoted from `unread`, and the corresponding row
in `R7_FINAL_THEOREM_COMPARATOR_MATRIX_20260923.md` remains `source_limited`.
The next valid action is still recovery of the primary PDF, an author-accepted
manuscript, or library-supplied pages containing actual theorem statements.
