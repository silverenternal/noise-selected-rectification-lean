# R4 coalescing-contact submission readiness

Status: **analytic manuscript draft complete; not submission-ready.**

This is the decision matrix for the current one-week manuscript vehicle,
`manuscript/r4_coalescing_contact/main.tex`. It does not make a priority or
journal-tier claim. A row is passed only when its linked evidence has the
scope stated in the row.

| Requirement | Current evidence | Status | Remaining action |
|---|---|---|---|
| Precise main theorem | The compact transition T1, normalized TV law T2, quantitative fused boundary, canonical matching M1, separated-coalescing original-variable expansions T3, global moving-parameter law, and `thm:branch-adapted-canonical-law` are stated in `manuscript/r4_coalescing_contact/main.tex`; the last target deliberately retains `rho(tau)` near the second root | passed at stated scalar scope | Preserve the exact bounded-continuous/global-Holder prior distinctions and scalar scope in every revision. |
| Complete conventional proof | `R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md` proves T1/T2/M1; `R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md` proves the fused boundary; `R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md` proves positive T3; `R4_NEGATIVE_SEPARATED_COALESCING_EXPANSION_EVIDENCE_20260915.md` proves its reflected negative member; `R4_BRANCH_ADAPTED_CANONICAL_LAW_EVIDENCE_20260915.md` proves the contact-adapted uniform bound | passed conventionally at stated scalar scope; branch-adapted independent and repaired post-integration audits are `R4_BRANCH_ADAPTED_CANONICAL_LAW_{INDEPENDENT_AUDIT,POST_INTEGRATION_AUDIT}_20260915.md` | Final release audit, direct-comparator sufficiency, and journal-fit evidence remain required. |
| Reproducible source build | `R4_BRANCH_ADAPTED_CANONICAL_LAW_POST_INTEGRATION_AUDIT_20260915.md` records two clean halt-on-error builds of the current eight-page source, final-log diagnostics, embedded fonts, and rendered pages 6--7 | passed | Re-run after bibliography and journal style are added. |
| Formal calibration | `R4CoalescingContactLeanAtoms.lean` and `R4_COALESCING_CONTACT_LEAN_ATOMS_20260914.md` are registered in the Lake/trusted audit; exact scale and width algebra are checked, while analytic asymptotics remain conventional proofs | passed | Keep the appendix wording limited to the registered algebraic statements. |
| Theorem-level primary-source comparison | Temme/Bleistein, Berglund--Gentz's parameter-uniform nonquadratic capacity crossover, Bennett--Howls--Nemes--Olde Daalhuis's arbitrary-degeneracy fixed-phase theorem, and the unique-nondegenerate SSW and Helin--Kretschmann normalized-law theorems are recovered. `R4_PRIORITY_DIRECT_COMPARATOR_RERUN_20260914.md` adds a fresh P/U/N/S screen and excludes a recovered Exact-WKB lexical false positive. Their checked hypotheses do not directly include R4, but a parameter-uniform real-Laplace or normalized-law theorem for permanently degenerate coalescing minima remains unrecovered. | blocked | Recover and compare a direct permanently-degenerate, multi-minimum parameter-uniform theorem; retain the existing non-inclusion boundaries. |
| Novelty/priority conclusion | No primary-source exclusion exists | blocked | Do not use `first`, `novel`, `original`, or a Q2-fit claim in the manuscript until the preceding row passes. |
| Bibliography and related-work section | `main.tex` now cites checked Temme, Bleistein, Berglund--Gentz, Bennett--Howls--Nemes--Olde Daalhuis, Schillings--Sprungk--Wacker, and Helin--Kretschmann sources with scope-qualified prose | in_progress | Add the explicit hypothesis/conclusion comparison table only after the remaining source gate is resolved. |
| Journal selection and formatting | No journal shortlist or style file has been chosen | open | Choose after the theorem and priority gate support a defensible scope. |
| Final package | Title/abstract/main proof draft exists; comparison table, references, reproducibility appendix, and cover-letter facts are incomplete | in_progress | Complete only after all evidence rows above pass. |

## Decision rule

The current draft is eligible for proof review and source audit. It is not
eligible to be marked `submission_ready` merely because its scalar analytic
package is complete. If a recovered primary theorem subsumes the package,
change the contribution or retire it as the high-originality lead; retain the
proof as a calibrated case study.
