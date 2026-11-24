# R4 Connor--Curtis--Farrelly NTRS reprint recovery falsification

Status: **theorem text remains `unread`; R4 remains `priority_unverified`.**
This is a bounded recovery/falsification atom for the closest unread R4
comparator. It establishes that the public NASA Technical Reports Server
(NTRS) record is metadata-only in this replay. It is not a theorem-level
comparison, and it supplies no novelty, priority, journal, or submission
claim.

## R4 feature being screened

The active R4 fallback concerns the positive real evidence family

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
tau = eps^(1/(m+n)) lambda,
```

with permanently degenerate separated contacts when `m > 1` or `n > 1`.
The source gate needs printed primary pages that state an integral, its
parameter hypotheses and uniformity set, and a conclusion. Only those pages
could test R4's compact-scale evidence/T1, normalized-TV/T2, separated
matching/M1, or every-path separated expansion/T3.

The closest unread lead is J. N. L. Connor, P. R. Curtis, and D. Farrelly,
*The uniform asymptotic swallowtail approximation: practical methods for
oscillating integrals with four coalescing saddle points*, *Journal of Physics
A: Mathematical and General* **17** (1984), 283--310,
DOI [`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016).

## New recovery route and reproducible outcome

On 2026-09-14, the exact NTRS citation endpoint was recovered:

```text
https://ntrs.nasa.gov/api/citations/19840040799
```

The response was JSON, SHA-256
`0dff2e24b096e976d25ab775b68589113b4007295189bbb2361ea36b1da6254a`.
Its stable public landing record is
[NTRS citation 19840040799](https://ntrs.nasa.gov/citations/19840040799).
The endpoint identifies the same title, authors, *Journal of Physics A*,
volume 17, February 1984, and ISSN `0305-4470`. It further labels the item
as

```text
stiType: REPRINT
stiTypeDetails: Reprint (Version printed in journal)
distribution: PUBLIC
```

This made NTRS the strongest remaining public recovery lead because it
describes the target as a journal reprint. The same response nevertheless
contains the decisive availability fields

```text
disseminated: METADATA_ONLY
downloadsAvailable: false
downloads: []
```

and its copyright object says `publisherPermissionOrRightsToDistribute:
false`. Requests to the natural NTRS download forms

```text
https://ntrs.nasa.gov/api/citations/19840040799/downloads/19840040799.pdf
https://ntrs.nasa.gov/api/citations/19840040799/downloads/19840040799.txt
https://ntrs.nasa.gov/api/citations/19840040799/downloads/19840040799
```

all returned the same 40-byte JSON error response (SHA-256
`25d270f1a4ab503440f2d8a11da3f607a3e611c317528d91aaed52996b5c03cc`),
rather than a document. Thus this official record does not contain a
retrievable reprint despite its `PUBLIC` metadata classification.

## Readable content and comparison limit

NTRS supplies only the following abstract-level description: the work gives
practical numerical methods for a uniform swallowtail approximation to
oscillating integrals with four coalescing saddle points, treats numerical
evaluation of a swallowtail canonical integral and its derivatives, and also
addresses a butterfly canonical integral. This confirms an oscillatory
canonical-integral object. It does **not** state the original integral,
stationary-point multiplicities, a theorem hypothesis, a parameter-uniform
remainder, or a conclusion in a form that can be tested against R4.

| Required R4 comparison item | What the NTRS record actually provides | Decision |
| --- | --- | --- |
| Source integral and real/complex contour | Abstract says "oscillating integrals" and a swallowtail canonical integral; no displayed integral or contour | Cannot compare with R4's positive real evidence integral. |
| Separated-contact multiplicities | No stationary-point order condition appears | Cannot decide applicability to permanently degenerate contacts. |
| Uniformity region and asymptotic theorem | No theorem, proposition, equation, or page image is available | Cannot test T1, M1, or T3. |
| Normalized probability law or TV conclusion | No probability-law content appears | Cannot test T2. |

Accordingly, the result is a **falsified recovery route**, not a
non-subsumption result. The official NTRS metadata identifies the source and
its broad oscillatory subject, but it cannot support a theorem-level
inclusion or exclusion decision.

## Cross-checks and next decision

The result agrees with two independent metadata paths replayed on the same
date:

| Service | Reproducible locator and result | Consequence |
| --- | --- | --- |
| Crossref | `https://api.crossref.org/works/10.1088/0305-4470/17/2/016`, SHA-256 `a27042b7d482acd24e8fdb4ab6d4705b66f2ea7cc89afc431aac1846048b4cfe` | It exposes only the legacy IOP PDF link, already access-gated in `R4_CONNOR_CURTIS_FARRELLY_PRIMARY_RECOVERY_BOUNDARY_20260914.md`. |
| OpenAlex | `https://api.openalex.org/works/https://doi.org/10.1088/0305-4470/17/2/016`, SHA-256 `7f96d816b2e7837acb743be903ee7665483619af684440a4c0d84df463f7d997` | `is_oa: false`, `oa_url: null`, `any_repository_has_fulltext: false`; it gives no alternate manuscript locator. |

The NTRS reprint route is retired. The source itself remains `unread` at
theorem level, so R4 remains `priority_unverified`. Reopen this source gate
only on recovery of lawful readable primary pages with page numbers and
theorem/equation locators; then compare their hypotheses and conclusion with
T1, T2, M1, and T3 before changing any claim language.

## Workflow record

* **Finite blueprint:** test the only newly surfaced public reprint record
  before spending effort on secondary metadata.
* **Small checkable atom:** inspect its machine-readable availability and
  download fields, then request each advertised natural download shape.
* **Adversarial scope check:** distinguish metadata/abstract text from
  theorem pages; do not infer simple or degenerate saddle hypotheses from the
  title "four coalescing saddle points".
* **Route decision:** NTRS recovery is retired; no R4 theorem or manuscript
  claim changes.
