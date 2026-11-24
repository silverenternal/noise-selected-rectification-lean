# R4 uniform permanently-degenerate real-Laplace source audit

Status: **`priority_unverified`**.  This is a source-recovery record, not a
novelty claim.  It asks the narrow question left open by the prior R4 audits:
whether a readable primary theorem already gives a *parameter-uniform,
positive real-Laplace* asymptotic for two contacts which remain algebraically
degenerate before their separation tends to zero.

## Candidate and comparison keys

For positive integers `m,n`, bounded continuous `rho >= 0` with `rho(0)>0`,
and

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta = eps^(1/(m+n)), lambda = tau/delta,
```

the completed scalar results are T1 (compact-`lambda` evidence profile), T2
(compact-`lambda` total-variation convergence of normalized scaled laws), M1
(the two explicit separated-end powers), and T3 (the original-variable
expansion on every `lambda -> +infinity` path).  Their exact hypotheses and
proofs are in `R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` and
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`.

When `m>1` or `n>1`, the two real zeroes have stationary multiplicities
`2m-1` and `2n-1` for every `tau>0`.  Thus a result about a pair which is
simple until collision does not directly cover the tested family.

## Read primary theorem texts

### Bennett--Howls--Nemes--Olde Daalhuis (2018)

* T. Bennett, C. J. Howls, G. Nemes and A. B. Olde Daalhuis, *Globally Exact
  Asymptotics for Integrals with Arbitrary Order Saddles*, **SIAM J. Math.
  Anal.** 50 (2018), 2144--2177, DOI
  [`10.1137/17M1154217`](https://doi.org/10.1137/17M1154217).
* Recovered repository PDF: `https://kar.kent.ac.uk/68713/1/M115421.pdf`,
  SHA-256
  `4120efd9c2254d252c5fef408437f6bd0a82e528f8f70c648c398c8b57750064`.
  The printed theorem/setup pages read are 2147--2150; the arbitrary-order
  remainder and a coalescing-saddle example were additionally checked on
  2162--2163.  This recovery is independently documented in
  `R4_PERMANENTLY_DEGENERATE_COALESCENCE_SOURCE_AUDIT_20260914.md`.

On printed p. 2147 the order of a critical point is defined by derivatives of
an analytic complex phase.  Equations (9)--(12) on p. 2150 give the expansion
and exact remainder for a fixed steepest-descent contour, with a finite set
of adjacent saddles of arbitrary orders.  The required hypotheses include
analytic phase/amplitude and the relevant complex contour geometry.

This is verified prior art for arbitrary-order adjacent saddles.  It does
**not** state a family `f_tau`, a parameter region uniform in `tau`, a
positive real measure, normalization/TV, the R4 scaling, M1, or T3.  The
fixed-phase theorem therefore does not instantiate the candidate, while it
does rule out presenting arbitrary-order degeneracy itself as a new device.

### Temme (1983, 1985) and Bleistein (1968)

These readable primary texts supply the established coalescence methodology
boundary.  Their PDF hashes and exact locators are in
`R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`.

* N. M. Temme, **Analysis** 3 (1983), Theorem 3.3 on report p. 11, is uniform
  for an endpoint and one moving *simple* saddle.
* N. M. Temme, **Quart. Appl. Math.** 43 (1985), Theorems 2.1 and 3.2 on
  printed pp. 107 and 109, assumes a unique *simple positive* saddle.
* R. Bleistein, **Indiana Univ. Math. J.** 17 (1968), 533--559, assumes all
  distinct stationary points are simple in (2.3), printed p. 535, although it
  constructs canonical polynomial forms and a uniform remainder for their
  coalescence in (2.35), p. 541.

The permanently-degenerate R4 instances with `m>1` or `n>1` violate the
checked simple-saddle hypotheses.  These texts consequently establish that
uniform coalescing-saddle analysis and catastrophe-style canonical forms are
classical, but do not provide a direct theorem-level inclusion for T1--T3.

## High-relevance comparator recovery status

The following leads were initially recovered from metadata. Berglund--Gentz
is now read at theorem level; the remaining metadata-only entries are deliberately
not used as either positive or negative priority evidence.

| Lead | Why relevant | Retrieval result on 2026-09-14 | Status |
| --- | --- | --- | --- |
| S. O. Rice, *Uniform Asymptotic Expansions for Saddle Point Integrals--Application to a Probability Distribution Occurring in Noise Theory*, **Bell System Technical Journal** 47 (1968), 1971--2013, DOI [`10.1002/j.1538-7305.1968.tb01099.x`](https://doi.org/10.1002/j.1538-7305.1968.tb01099.x) | Uniform saddle-point asymptotics and a probability-distribution application. | The original Wiley endpoint was blocked, but the primary scan is readable at Internet Archive. The source and its Section IV/Appendix E scope are audited in `R4_DIRECT_DEGENERATE_COALESCENCE_COMPARATOR_20260914.md` and revalidated in `R4_RICE_1968_ARCHIVE_RECOVERY_RECONCILIATION_20260914.md`. | **read; two-simple-saddle Airy/coalescence methodology and a probability application, but no permanently-degenerate real-Laplace or normalized-TV inclusion.** |
| N. Berglund and B. Gentz, *The Eyring--Kramers law for potentials with nonquadratic saddles*, *Markov Processes and Related Fields* 16 (2010), 549--598, arXiv [`0807.1681`](https://doi.org/10.48550/arXiv.0807.1681) | Directly concerns small-noise asymptotics with nonquadratic critical geometry and a parameter-uniform pitchfork crossover. | HAL's search API supplied the new-domain PDF locator; the recovered 43-page HAL file and Theorems 3.2, 4.2, 4.4 are audited in `R4_BERGLUND_GENTZ_PRIMARY_COMPARATOR_20260914.md`. | **read; strong methodological/crossover precedent, but no direct R4 evidence/TV inclusion.** |
| J. N. L. Connor, P. R. Curtis, and D. Farrelly, *The uniform asymptotic swallowtail approximation: practical methods for oscillating integrals with four coalescing saddle points*, **J. Phys. A: Math. Gen.** 17 (1984), 283--310, DOI [`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016) | The title identifies oscillating integrals with four coalescing saddle points, so it is a high-relevance canonical-integral lead. | On 2026-09-14 the publisher `.../pdf` route returned a subscription turnaway HTML document, SHA-256 `2876c7974733135083f1410c531dee89454583fe8e32ea020fa8024a2dfa94d4`, rather than a PDF. OpenAlex reports no OA location (response SHA-256 `7f96d816b2e7837acb743be903ee7665483619af684440a4c0d84df463f7d997`); an Internet Archive exact-title search returned zero records (response SHA-256 `c9557755048074b5bce2aede374d5095fa45188717b7687c931109adde7aa551`). The landing HTML identifies the bibliographic record and says the object is an oscillating integral, but no theorem pages were read. | **unread; no theorem-level inclusion or exclusion decision.** |

The original Wiley access failure remains a reproducible retrieval fact, not
evidence that the Rice article fails to cover R4. Its later Internet Archive
recovery supersedes `unread` for Rice only. The swallowtail entry remains
unread, and neither access fact is priority evidence.

## Feature comparison and decision

| Feature | Read source support | Decision |
| --- | --- | --- |
| Permanently degenerate separated contacts | Bennett et al. treats arbitrary-order adjacent saddles for a fixed analytic complex phase. | Prior methodological/fixed-phase precedent; no general originality claim. |
| Uniform transition as separation changes | Temme and Bleistein provide uniform coalescence under simple-contact standard forms. | Classical methodology, but checked hypotheses do not cover general `m,n>1`. |
| R4 critical power `tau=eps^(1/(m+n))*lambda` | No recovered theorem gives this real monomial family or its exact scaling. | Not established as prior or new. |
| T1 evidence profile | No checked theorem controls a real positive `f_tau` family on compact scaled separation. | Direct inclusion unresolved. |
| T2 normalized real law in TV | No checked asymptotic theorem states normalized TV convergence. | Direct inclusion unresolved. |
| M1 and T3 separated matching | No checked theorem gives the R4 two-root real formula or all separated-coalescing paths. | Direct inclusion unresolved. |

The direct uniform permanently-degenerate real-Laplace comparator requested by
the R6 gate has **not** been recovered at theorem level.  This is a search
gap.  R4 remains `priority_unverified`, cannot be labelled first/novel or
submission-ready, and requires readable primary theorem pages for the
remaining unread swallowtail lead (or equivalent sources) before its priority
status may change.
