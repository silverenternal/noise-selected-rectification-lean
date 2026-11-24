# R7 final-theorem comparator matrix (2026-09-23)

**Status:** bounded theorem-page matrix completed; priority remains
`unverified`. The matrix records only source statements actually recovered in
the repository, and marks all other routes `source_limited` rather than making
an inference from absence.

## Target screened

The active R7 result is the exact fixed two-dimensional Gaussian family in
`manuscript/r2_beta_phase/log_tail_section.tex`, Theorem `thm:log-tail`:
noncompact attained zero line, normal coefficient tending to zero at infinity,
three tail regimes, exact normalizer scales, and total-variation laws after
family-dependent escape coordinates. Its bounded-coefficient refinements stay
inside that family. A comparator must be judged against these features, not
only against the phrase “Laplace asymptotics”.

| Comparator | Primary theorem/page evidence retained | Direct comparison result | Verdict |
| --- | --- | --- | --- |
| Hwang (1980), Thms. 2.1, 3.1 | printed pp. 1179--1182; rechecked in `R7_HWANG_1980_FRESH_PRIMARY_REPLAY_AND_CURRENT_SCOPE_AUDIT_20260915.md` | finite nondegenerate minima or finitely many compact smooth components; ordinary weak limits. It supplies neither unbounded zero line/coercivity loss nor escape-coordinate TV. | `non-subsumed` at these displayed theorem scopes |
| Piterbarg--Fatalov (1995), Thms. 3.3, 3.4 | pp. 1167--1172, independently replayed in `R7_HWANG_PITERBARG_POST_INTEGRATION_INDEPENDENT_AUDIT_20260914.md` | compact smooth nondegenerate manifold or finitely many boundary points; scalar asymptotic expansions. | `non-subsumed` at these displayed theorem scopes |
| Fatalov (2017), Theorem 3 / Condition B.2 | page-level record `R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_PRIMARY_COMPARATOR_20260914.md` | compact one-dimensional minimizer manifold and scalar tail probability asymptotic. | `non-subsumed` at displayed scope |
| Athreya--Hwang (2010) | no readable theorem page; 2026-09-23 publisher replay returned abstract/metadata HTML but no article body or PDF, recorded in `R7_ATHREYA_HWANG_PUBLIC_ABSTRACT_REPLAY_20260923.md` | discovery lead only; abstract is not theorem evidence. | `source_limited` |
| Ellis--Rosen II (1981), Theorems 1 and 3 / Lemma 1(a) | readable Springer primary PDF, printed pp. 153--159 and 161--173; recovery/hash in `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md` | compact smooth nondegenerate minimum manifold; unnormalised expansion and bounded-continuous/weak normalized limit. It does not supply an unbounded zero line, coercivity loss at infinity, or escape-coordinate TV. | `non-subsumed` at these displayed theorem scopes |
| Ellis--Rosen I (1982) | no readable theorem page recovered; the tested AMS public PDF endpoint returned a Cloudflare challenge, recorded in `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md` | no theorem statement to compare. | `source_limited` |

## Limits and next condition

The four `non-subsumed` cells are theorem-specific comparisons. They do not
show that no other literature subsumes R7, and they do not establish firstness,
originality, journal fit, Q2 status, or submission readiness. The two
`source_limited` rows (Athreya--Hwang and Ellis--Rosen I) remain open only until a lawful readable source gives a
theorem/page locator; at that point this matrix must be rerun against the
final displayed R7 claim.

## Source-integrity recheck (2026-09-23 HKT)

This recheck distinguishes bibliographic confirmation from theorem evidence.
It did not conduct an exhaustive literature search and does not alter the
matrix verdicts.

| Row | Current checkable source basis | Recheck disposition |
| --- | --- | --- |
| Hwang (1980) | The retained primary-PDF/printed-page recovery has SHA-256 `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`; Crossref's live DOI record for `10.1214/aop/1176994579` returned the title, *The Annals of Probability*, and print date 1980-12-01. | `verified` as a source-anchored, displayed-theorem comparison; its **mathematical** row remains `non-subsumed` only at Theorems 2.1 and 3.1. |
| Piterbarg--Fatalov (1995) | The retained independent audit identifies the readable Math-Net PDF and the printed theorem locators on pp. 1167--1172. No new live theorem-page fetch was required or substituted for that retained primary-text evidence. | `verified` as retained theorem-page evidence; its **mathematical** row remains `non-subsumed` only at Theorems 3.3 and 3.4. |
| Fatalov (2017) | The retained Math-Net primary PDF has SHA-256 `5eb0a9a22c996bb087e423e96361446e274ffc1adb386f7f1efb4977aae60874`; Crossref's live DOI record for `10.4213/tmf9171` returned the Russian/English title variants and print date 2017-06. | `verified` as a source-anchored, displayed-theorem comparison; its **mathematical** row remains `non-subsumed` only at Theorem 3/Condition B.2. |
| Athreya--Hwang (2010) | A 2026-09-23 Springer replay reached readable metadata/abstract HTML but the page declares `hasAccess: NoAccess` and `Full HTML: N`; both PDF and article routes returned HTML, not theorem pages. Exact response hashes are in `R7_ATHREYA_HWANG_PUBLIC_ABSTRACT_REPLAY_20260923.md`. | `source_limited`; abstract and metadata do not justify either inclusion or non-inclusion. |
| Ellis--Rosen II (1981) | A readable Springer primary PDF was recovered on 2026-09-23: 29 pages, SHA-256 `8f12662bf8c298521b3666ac3461e60853232159a393a2913123141d71033b2d`, printed pp. 153--181.  Theorem 1/3 and Lemma 1(a) were read and compared in `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md`. | `verified` as a source-anchored, displayed-theorem comparison; its **mathematical** row is `non-subsumed` only at those statements. |
| Ellis--Rosen I (1982) | The tested AMS public PDF endpoint produced a 5,618-byte Cloudflare challenge HTML response, not theorem text; the exact response hash and locator are in `R7_ELLIS_ROSEN_II_PRIMARY_COMPARATOR_AUDIT_20260923.md`. | `source_limited`; this is not negative evidence of subsumption. |

The only conclusion supported by this recheck is the bounded row-by-row one:
four displayed source statements have traceable primary-text evidence and two
candidate routes do not (Athreya--Hwang and Ellis--Rosen I). It supplies no priority, firstness, originality,
journal-ranking, or submission claim.
