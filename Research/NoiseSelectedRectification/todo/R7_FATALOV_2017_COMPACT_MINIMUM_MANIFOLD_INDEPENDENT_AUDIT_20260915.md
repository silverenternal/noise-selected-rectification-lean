# Independent audit: R7 Fatalov 2017 compact-minimum-manifold comparator

Status: **independent primary-PDF replay passes after one precision repair to
the evidence record.** This audit checks only
`R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_PRIMARY_COMPARATOR_20260914.md`.
Fatalov 2017 is not integrated into the current manuscript, so no manuscript
claim, bibliography, or release artifact is audited here. This produces no
priority, novelty, exhaustive-search, journal-rank, or submission-readiness
claim; R7 remains `priority_unverified`.

## Independent retrieval and language check

On 2026-09-15 this audit independently requested the Math-Net endpoint with a
distinct user-agent:

```sh
curl -L --fail --silent --show-error -A 'Mozilla/5.0 (independent audit)' \
  'https://www.mathnet.ru/php/getFT.phtml?jrnid=tmf&paperid=9171&what=fullt&option_lang=eng' \
  -o /tmp/r7_fatalov_2017_independent_20260915.pdf
file /tmp/r7_fatalov_2017_independent_20260915.pdf
sha256sum /tmp/r7_fatalov_2017_independent_20260915.pdf
pdfinfo /tmp/r7_fatalov_2017_independent_20260915.pdf
pdftotext -layout /tmp/r7_fatalov_2017_independent_20260915.pdf \
  /tmp/r7_fatalov_2017_independent_20260915.txt
```

The response is a PDF with SHA-256
`5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`,
matching the evidence record. `pdfinfo` reports 17 pages and the Russian
title/author. Thus, despite the `option_lang=eng` URL parameter and English
Math-Net metadata page, the recovered theorem text is the Russian original
printed pp. 456--472. The source record accurately labels its primary locators
as printed Russian pages and does not represent that PDF as an English
translation.

## Theorem-scope replay

The independent extraction located the following source passages.

| Audit claim | Independent primary-text locator | Result |
| --- | --- | --- |
| Theorem 1 is a scalar large-deviation probability asymptotic. | Printed pp. 459--460, Theorem 1, (1.15)--(1.17): the displayed object is `P{integral |xi(t)|^p dt > u^p}` and the conclusion is `c_1 exp(-C u^2)(1+o(1))`. | Accurate. It is not a statement of a normalized tilted measure or an escape-coordinate law. |
| The abstract theorem assumes a compact minimizer manifold and gives a scalar probability asymptotic. | Printed pp. 463--465: B.2 says the quadratic form reaches its minimum on a one-dimensional twice differentiable `компактном многообразии M`; Theorem 3, (3.5), gives `P_A(uD)` as a scalar asymptotic. | Accurate. This excludes direct instantiation by R7's noncompact zero line at the stated hypothesis level. |
| The application uses a compact minimizer set. | Printed pp. 466--467: (4.10)--(4.12) define `M_0`, its negative, and say `M=M_0 union (-M_0)` is a compact one-dimensional manifold. | Accurate. |
| The checked theorem statements provide neither a normalized escape law nor total-variation convergence. | Theorem 1 and Theorem 3 are the only outcome statements used by the record; both are scalar tail probabilities. | Accurate at the displayed-theorem scope. It is not an assertion about uninspected work. |

## Precision repair

The original comparison said the concrete application had a "fixed positive
normal nondegeneracy condition". B.3 actually states strict positivity for
each nonzero normal direction at each point of `M`; the passage itself does not
state a single uniform positive lower-bound constant. The evidence record has
therefore been repaired to say "B.3's pointwise strict normal nondegeneracy
condition on that compact `M`". This does not change the non-inclusion result:
the compactness requirement in B.2 already fails for R7.

## Disposition

The evidence record's feature table is now supported by independently replayed
theorem text. It remains a theorem-level comparison to Fatalov 2017 alone and
does not establish that no direct R7 comparator exists.
