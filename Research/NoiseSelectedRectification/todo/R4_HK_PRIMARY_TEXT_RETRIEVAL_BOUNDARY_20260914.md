# R4 Helin--Kretschmann primary-text retrieval boundary

Status: **read primary comparator; theorem-level non-inclusion established.**
This began as a reproducible retrieval record for the normalized-law
comparator left open in `R4_NORMALIZED_LAW_SOURCE_RECOVERY_20260914.md`.
The later archived-PDF recovery below now permits a limited theorem-level
comparison. It does not establish R4 priority or novelty.

## Candidate features requiring comparison

The R4 result to be compared is the scalar family

```text
rho(x) exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
tau = eps^(1/(m+n)) lambda,
```

with bounded continuous `rho`, two zero-energy contacts for `tau > 0`, and a
fused contact at `tau = 0`.  The required theorem-level comparison keys are:

| Key | R4 assertion that must be matched against source text |
| --- | --- |
| Hypotheses | two possibly permanently degenerate minima; `tau` varies with `eps`; only bounded-continuous prior in the scalar statement |
| Object | normalized positive real law |
| Metric/conclusion | compact-`lambda` total-variation convergence to a non-Gaussian scaled profile |
| Further conclusion | separated-end matching M1 and every-path original-variable expansion T3 |

## Primary comparator located but not read

* T. Helin and R. Kretschmann, *Non-asymptotic error estimates for the
  Laplace approximation in Bayesian inverse problems*, **Numerische
  Mathematik** 150 (2022), 521--549, DOI
  [`10.1007/s00211-021-01266-9`](https://doi.org/10.1007/s00211-021-01266-9),
  preprint [`arXiv:2012.06603`](https://doi.org/10.48550/arXiv.2012.06603).

Crossref's record has text-mining links for both the publisher PDF and HTML;
OpenAlex and Unpaywall identify the published version as CC-BY and list these
three full-text locations:

```text
https://link.springer.com/content/pdf/10.1007/s00211-021-01266-9.pdf
https://link.springer.com/article/10.1007/s00211-021-01266-9/fulltext.html
https://arxiv.org/pdf/2012.06603
```

OpenAlex additionally lists the Wuerzburg repository landing record
`https://opus.bibliothek.uni-wuerzburg.de/frontdoor/index/index/docId/26539`,
but does not supply a direct PDF URL.

## Reproducible recovery attempts on 2026-09-14

| Endpoint | Result | Theorem text obtained? |
| --- | --- | --- |
| Publisher PDF and article/full-text HTML, including HTTP/1.1 requests | TLS `bad record mac` after redirect; zero-byte body | No |
| `arxiv.org/pdf/2012.06603v2`, `export.arxiv.org`, and arXiv API | connection reset before a body | No |
| ar5iv and arXiv Vanity mirrors | connection reset/timeout | No |
| Wuerzburg repository landing page | HTTP 200, 4,641-byte Anubis JavaScript challenge rather than a record or PDF | No |

These results establish only an access boundary.  The title, abstract,
metadata, CC-BY flag, and a journal's subject classification do not establish
a theorem's hypotheses, its probability metric, its treatment of degenerate
or multiple minimizers, or a uniform coalescing parameter regime.

## Bounded arXiv replay

On 2026-09-14, a fresh one-shot replay used

```sh
curl -L --connect-timeout 10 --max-time 40 \
  'https://arxiv.org/pdf/2012.06603'
curl -L --connect-timeout 10 --max-time 40 \
  'https://export.arxiv.org/pdf/2012.06603'
curl -L --connect-timeout 10 --max-time 40 \
  'https://arxiv.org/e-print/2012.06603'
```

All three requests ended with curl exit `35`, `Recv failure: Connection reset
by peer`, before an output file was created. No retry loop was used. This is
consistent with the earlier arXiv access boundary, but it yields neither a
PDF/source archive nor a theorem-level comparison.

## Historical theorem/hypothesis/conclusion matching decision

| Comparison item | Primary theorem page read? | Decision |
| --- | --- | --- |
| Helin--Kretschmann hypotheses vs. two degenerate moving R4 contacts | No | **unverified** |
| Helin--Kretschmann conclusion vs. R4 normalized-TV T2 | No | **unverified** |
| Helin--Kretschmann parameter dependence vs. `tau = eps^(1/(m+n)) lambda` | No | **unverified** |
| Helin--Kretschmann result vs. M1/T3 | No | **unverified** |

No non-inclusion statement is made here.  A source can be compared only after
its theorem statement and assumptions are read.  This record therefore leaves
R4 `priority_unverified`, and it must not be used to call the R4 package
first, novel, high-originality, publication-ready, or a Q2 candidate.

## Archived primary-PDF recovery and comparison

On 2026-09-14, a public Internet Archive CDX query for the exact arXiv PDF
returned the HTTP-200 capture timestamp `20241130064035`. The immutable
capture URL

```text
https://web.archive.org/web/20241130064035id_/https://arxiv.org/pdf/2012.06603
```

returned a 25-page PDF titled *Non-asymptotic error estimates for the Laplace
approximation in Bayesian inverse problems*, with authors Tapio Helin and
Remo Kretschmann and SHA-256

```text
150393331355962bd3383f620e94bbf933abe47eb78c15a1611e4ce08b7d06bc.
```

The checked text is Assumptions 3.1--3.3 and Theorem 3.4 on printed p. 6,
Corollary 4.4 on p. 16, and Assumptions 5.1--5.2 with Theorem 5.3 on printed
pp. 18--19. Theorem 3.4 is a non-asymptotic bound on the TV distance between
a posterior and its Gaussian Laplace approximation. Assumption 3.1 requires
`Phi,R` in `C^3`, a **unique global minimizer**, and a **positive-definite
Hessian** at that minimizer. Assumption 3.3 also imposes a global quadratic
lower bound in the associated Hessian norm. The parameterized Theorem 5.3
retains, through Assumption 5.1, a unique minimizer with positive-definite
Hessian for every parameter value in its interval.

| Comparison item | Checked source condition | R4 decision |
| --- | --- | --- |
| Number of minima | Unique global MAP is required. | At every `tau>0`, R4's squared residual has the two global zeroes `0` and `tau`; the source does not instantiate R4. |
| Degeneracy at merger | The Hessian at the unique MAP must be positive definite. | At `tau=0`, R4 has the fused algebraic contact and no such nondegenerate Gaussian Laplace point. |
| Parameter regime | Theorem 5.3 keeps unique positive-definite minimizers under perturbation. | It does not cover `tau=epsilon^(1/(m+n))*lambda` with merging minima. |
| Conclusion | A TV bound to one Gaussian Laplace approximation. | It establishes TV as prior methodology, but not R4's non-Gaussian compact-parameter profile or M1/T3. |

This is a checked non-inclusion under the source's explicit hypotheses, not a
priority conclusion. R4 remains `priority_unverified`.

## Next evidence gate

Recover a primary PDF/HTML body, preserve it with a hash and printed-page or
stable-HTML locators, then record the theorem statement verbatim enough to
check: (1) number and degeneracy of minimizers, (2) parameter-uniformity,
(3) the normalized-law metric, and (4) whether a separated coalescing limit
appears.  Until then, the existing SSW comparison remains the only
theorem-page normalized-law comparison recorded for R4.
