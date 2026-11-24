# G1 literature-audit evidence (2026-09-12)

This is an evidence audit of the G1 rows in `05_execution_ledger.md`.  It
does not assert historical priority.  A row is only `passed` when the G1
acceptance gate is met: theorem-number hypotheses and conclusions, an
explicit outside-hypotheses witness, a non-equivalence argument for the
global condition, and a promote/narrow/retire decision.

The comparator-by-comparator evidence level and gate decision are summarized
in `todo/G1_COMPARATOR_COMPLETION_AUDIT_20260912.md`.

## Evidence inspected

* `P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md` contains theorem-number
  rows for Xu et al. Theorem 1, Cottom--Olsson Assumption 2/Theorem 1,
  Léger--Vialard's main theorem, Ievlev Assumptions 2.1/2.3 and Theorem
  3.23, Minea--Păltănea Theorem 1, and Barbe Theorem 5.1/Corollary 5.3.
  It states implication directions; the Xu appendix check is now recorded in
  `todo/G1_XU_APPENDIX_AUDIT_20260912.md` as completed for the checked source
  archive.
* `P2_N0_COMPARATOR_MATRIX.md` supplies explicit four-way implication tests
  for the active NSR-S target and records source-level checks for the closest
  comparators.  Its conclusion is deliberately a negative screen, not a
  priority claim.
* `P1_ESCAPING_POSTERIOR_COUNTEREXAMPLE.md` and the cited Lean modules give
  a concrete smooth Gaussian posterior with exact countable regular fibre,
  branchwise finite local coefficients, and certified non-tightness.  This
  is an outside witness for any proposed theorem that keeps only local
  clean-chart assumptions.
* `P2_INDEPENDENT_CLAIM.md` freezes NSR-S as a target theorem and explicitly
  says it is unproved; `P2_G0_EXACT_CLASS.md` defines the F-side class and
  labels the posterior conclusion as a promotion target.
* `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md` recovers and hashes the v1 PDF,
  HTML, source archive, and OAI metadata, then audits Assumptions 2.1/2.3 and
  Theorem 3.23. The older audit remains a historical transcription only.
* `G1_COTTOM_OLSSON_SOURCE_AUDIT_20260912.md` records a fresh source-archive
  hash and checks the unique-graph, uniform residual-coordinate, tail, and
  determinant-corrected penalty-limit hypotheses/conclusions.
* `G1_MINEA_PALTANEA_FETCH_AUDIT_20260912.md` records historical timeout
  attempts and the superseding archived primary recovery;
  `G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md` provides the PDF/text
  hashes and direct Theorems 1--3 audit.
* `G1_BARBE_SOURCE_AUDIT_20260912.md` records a fresh arXiv source hash and
  checks Theorem 5.1/Corollary 5.3 as a moving-asymptotic-set integral result,
  distinct from the fixed-fibre NSR-S posterior regime.
* `G1_LEGER_VIALARD_SOURCE_AUDIT_20260912.md` records a successful arXiv
  source-archive audit (with hash) of the single graph/diffeomorphism,
  uniform-tube, regularity, and quadratic lower-bound hypotheses.

## Gate-by-gate finding

| G1 requirement | Evidence | Finding |
|---|---|---|
| Exact hypotheses and theorem-level conclusions | The theorem-number matrix, P2 implication matrix, Xu, Cottom--Olsson, Barbe, Minea, and Ievlev primary-source audits | **Passed for G1-1.** The full G1 gate still requires intrinsic-condition separation in G1-2. |
| Concrete counterexample outside comparator hypotheses | Escaping posterior witness above | **Pass for the local-chart-only failure mode.** It does not by itself exclude every comparator's full hypothesis set; that implication must remain scoped. |
| Proof that `G_q` is not merely a summable chart envelope | P2 matrices state this as a requirement and give a kill criterion | **Missing.** No proof currently constructs two classes separating intrinsic `G_q` from an atlas summability assumption, nor proves the converse fails. |
| Promote/narrow/retire decision | P2 claim charter and kill criteria | **Narrow, provisional.** Keep NSR-S as a target theorem; do not promote it as proved or historically new. Retire automatically if a source is found with the complete implication. |

## Corrected G1 status

G1 is **not passed**. G1-1 is `passed` because the matrix and audited sources
provide the named theorem-level comparator screen. G1-2 is `in_progress`
because NSR-S is frozen as a target, while the required non-equivalence proof
for `G_q` versus a summable chart envelope
  is absent.  The existing counterexample supports narrowing, not promotion.

Next admissible evidence is either (a) a source-anchored appendix audit and
explicit separation proof for `G_q`, or (b) a documented retirement/narrowing
decision if a comparator subsumes the complete target.
