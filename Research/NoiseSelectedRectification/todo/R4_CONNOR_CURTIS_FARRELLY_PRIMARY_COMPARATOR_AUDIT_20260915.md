# R4 Connor--Curtis--Farrelly primary-comparator audit

Status: **`source_limited` at theorem level; `priority_unverified`.**  This
is a dated independent recovery replay for the unread direct-comparator lead.
It neither proves an inclusion nor a non-inclusion, and it does not support a
priority, novelty, journal-fit, or submission claim.

## Target and comparison standard

The target is J. N. L. Connor, P. R. Curtis, and D. Farrelly, *The uniform
asymptotic swallowtail approximation: practical methods for oscillating
integrals with four coalescing saddle points*, *Journal of Physics A:
Mathematical and General* **17** (1984), 283--310, DOI
[`10.1088/0305-4470/17/2/016`](https://doi.org/10.1088/0305-4470/17/2/016).

The current R4 statement is the scalar positive evidence family in
`manuscript/r4_coalescing_contact/main.tex`, Theorems
`thm:transition`, `thm:fused`, `thm:matching`, and
`thm:separated`:

```text
E(eps,tau) = integral_R rho(x)
  exp(-x^(2m) (x-tau)^(2n)/(2 eps^2)) dx,
delta_eps = eps^(1/(m+n)),  tau = delta_eps lambda.
```

Here `rho` is bounded and continuous with `rho(0)>0`.  For `m>1` or
`n>1`, the separated zeroes are permanently degenerate.  A valid source
comparison requires readable source pages containing the actual integral (and
contour), parameter hypotheses/uniformity domain, and stated conclusion.  It
would then be screened against:

| Key | R4 feature to compare |
| --- | --- |
| P | Positive real Laplace/evidence integral with permanently degenerate separated minima. |
| U | A stated uniform parameter neighbourhood through their collision. |
| N | A normalized-law conclusion in TV or a stated comparably strong metric. |
| S | Separated-to-coalescing matching sufficient to compare the canonical matching or every-path expansions. |

## 2026-09-15 recovery replay

All requests below were made on 2026-09-15 at 03:15 HKT using `curl -L`.
The retained `/tmp/r4_ccf_*_20260915.*` response files are retrieval evidence,
not article copies.  A `file` check was performed before treating anything as
a PDF.

| Route | Exact locator and retained response | Result |
| --- | --- | --- |
| Publisher PDF | `https://iopscience.iop.org/article/10.1088/0305-4470/17/2/016/pdf`; 14,371-byte HTML, SHA-256 `adfb0314cf4c6932dbe6869d5498ba770cef9d10a225826aa97ff2cf5a4ac7d7` | The response begins with a Radware/Perfdrive validation redirect and ends as HTML, not PDF. |
| Publisher download variant | Same PDF URL with `?download=1`; 14,371-byte HTML, SHA-256 `82ef2ebc7eacb151762e9c1408b4099778efb34c97bc199f07e1ab4744d247de` | No document was returned. |
| DOI and Crossref | DOI with `Accept: application/pdf`: 14,371-byte HTML, SHA-256 `bd489640b8ce925fe434f4208845ca0d51774eaf9aa55963627225a07a958985`.  Crossref `https://api.crossref.org/works/10.1088/0305-4470/17/2/016`: SHA-256 `a27042b7d482acd24e8fdb4ab6d4705b66f2ea7cc89afc431aac1846048b4cfe` | Crossref identifies only the publisher landing page and legacy `stacks.iop.org/.../pdf` link.  Neither content negotiation nor the registered link supplied a PDF. |
| Open-access registries | OpenAlex DOI record SHA-256 `e0ccd5594eba261be519462ecb4d1e2258e62cdb889e88748235a7bec627f748`; Unpaywall DOI record SHA-256 `5dd9d7df4ae56fb58f5a77e887ffb8ba05487faefee9e1738403c3ff956db357` | Both report closed access with no OA/repository PDF (`is_oa: false`, no OA locations, and no repository copy). |
| NTRS reprint | `https://ntrs.nasa.gov/api/citations/19840040799`; SHA-256 `0dff2e24b096e976d25ab775b68589113b4007295189bbb2361ea36b1da6254a` | The official record calls it a `REPRINT`, but has `disseminated: METADATA_ONLY`, `downloadsAvailable: false`, and `downloads: []`.  It does not expose the reprint pages. |
| Archive/repository exact-title search | Internet Archive advanced search SHA-256 `723e45a11fdc73ac70253a084e8bed196d45b97062c6a982812e4d7052204ba9`; Zenodo API SHA-256 `fb91b75ce15bb4825c97dc3a3f23f9f24b333657c81d2807c4f0c44b92d70312`; HAL API SHA-256 `316b596864c92e18c8f6688107ad49ecfc3fe632ebdc85efe82c65ed28ba8064`; Figshare search SHA-256 `4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945` | Each exact-title search returned zero records. |
| Scholarly-version screen | Google Scholar exact-title cluster `https://scholar.google.com/scholar?cluster=6787199021509739903`; 6-result HTML, SHA-256 `40b03b732b20501d2b30a11b7fd604fd89f81de42686fd65b13346862c13cee6` | Its six records link only to IOP metadata, ADS citation metadata, NTRS metadata, or citation entries; none is marked or linked as a PDF. |

The publisher, DOI, and legacy stacks attempts are three access shapes for
the same closed publisher object.  They establish an access boundary only;
they do not establish anything about the article's theorem scope.

## False-lead exclusion

OpenAIRE exact-phrase search returned two hits in a 2026-09-15 payload
(SHA-256 `a0d3981f64cf2892873b5d7c2c5a093811bd0c0abbb3925814d04de143be7b92`).
One is the actual target DOI above.  The other is *The uniform asymptotic
swallowtail approximation: Application to the collinear H+F2 chemical
reaction*, DOI `10.1063/1.446818`, with different authorship and object.
It is a distinct Journal of Chemical Physics paper and is excluded from this
audit; matching title words do not make it a copy or theorem source for the
J. Phys. A target.

The Scholar result snippets and NTRS abstract describe oscillatory integrals,
the swallowtail canonical integral, and complex-contour numerical quadrature.
They are metadata/abstract descriptions only.  They do not give the source
integral, saddle multiplicities, a theorem, a uniformity set, or an error
conclusion, so cannot be used to decide P, U, N, or S.

## Theorem-level comparison disposition

No Connor--Curtis--Farrelly theorem page, equation page, or readable article
PDF was recovered.  Consequently every comparison item is indeterminate:

| R4 key | Source-text evidence required | Current decision |
| --- | --- | --- |
| P | Displayed source integral/contour and stationary-point conditions | `unread`; no inclusion or exclusion. |
| U | A theorem or proposition stating the control-parameter domain | `unread`; no inclusion or exclusion. |
| N | A normalized-measure and distance conclusion | `unread`; no inclusion or exclusion. |
| S | A stated coalescing/separated matching conclusion and its regime | `unread`; no inclusion or exclusion. |

The broad phrase "oscillating integrals with four coalescing saddle points"
is insufficient to compare against R4's positive real normalized law.
In particular, it cannot justify inferring either a positive-Laplace reduction
or non-applicability from the title alone.

## Next recovery route

This public-web route is retired as `source_limited`.  The concrete next
route is lawful authenticated access to the DOI through an institutional IOP
subscription, or a library interlibrary-loan/document-delivery request for
*J. Phys. A* 17(2), pp. 283--310.  On receipt, retain the supplied file hash
and access date; record printed pages and theorem/equation locators; transcribe
the actual integral, contour, hypotheses, parameter domain, and conclusion;
then perform a P/U/N/S inclusion comparison against the four R4 theorems.
Until that replay exists, the target is not a read comparator and R4 remains
`priority_unverified`.

## Workflow record

* **Finite blueprint:** recover a primary theorem page before making any
  comparator decision.
* **Atomic evidence:** distinguish a real PDF/page from publisher challenge,
  index, abstract, and citation responses.
* **Adversarial check:** screen six Scholar versions and exclude the
  near-title chemical-reaction paper by its distinct DOI.
* **Disposition:** the public recovery route is `source_limited`; no R4
  theorem, manuscript, matrix, or ledger claim changed.
