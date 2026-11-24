# G2 dependency audit (2026-09-14)

Status: **audit only.** This file does not edit the execution ledger, promote
a gate, or turn a local/witness theorem into a general NSR-S theorem.

## Reconciled parent status

The authoritative G2 rows in `05_execution_ledger.md` and the current
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md` agree:

| parent gate | status | verified scope that does not close the parent | actual remaining obligation |
| --- | --- | --- | --- |
| G2-1 | `in_progress` | Local Borel-subcell area/COV identities, live reciprocal-Gram continuity, and actual local physical-rectangle coefficients are proved. | Construct a global measurable fibre/coarea (or equivalent cellwise Hausdorff) disintegration; identify the nonlinear inverse/tangent coefficient including Haar and normal factors; and give allocation/energy accounting that charges off-fibre mass once to the one intrinsic budget. |
| G2-2 | `in_progress` | Canonical Borel normal/tangent sections, raw-product Fubini, ambient square COV, local rectangle-to-own-slice mass bounds, finite allocated-slice charge sums, and conditional canonical tail transfer are proved. | Produce a charge-preserving measurable redistribution from disjoint allocated physical cells to F-derived rectangles, then prove relative normal-fibre COV/coarea and a same-piece Hausdorff-charge estimate with a tail-usable coefficient. The empty-slice obstruction rules out charging every allocated cell to its own trace. |
| G2-3 | `in_progress` | Positive-noise posterior probability, a periodic witness weak law, finite-head high-rank suppression, and conditional BL/weak-topology reassembly are proved. | Supply the general physical allocation and rescaled numerator/denominator limits, uniform intrinsic-tail domination, final physical coefficient assembly, and complement control needed to instantiate the conditional reassembly for arbitrary NSR-S data. |

`deferred by sprint` in the current reconciliation is a task-priority
disposition, not a mathematical gate status. It is consistent with
`in_progress` for each G2 parent.

## Passed atoms versus parent gaps

The following are verified predecessors, with their stated boundaries
preserved:

1. `G2_CANONICAL_NORMAL_TANGENT_SECTIONS_EVIDENCE_20260914.md` proves Borel
   coordinate subcells and their normal/tangent sections, but no product
   measure or Hausdorff comparison.
2. `G2_CANONICAL_SUBCELL_FUBINI_ATOM_EVIDENCE_20260914.md` proves raw product
   Fubini under its explicit integrability premise, but no nonlinear
   likelihood/Jacobian integrability or zero-normal charge identity.
3. `G2_RELATIVE_BOREL_SUBCELL_SQUARE_COV_EVIDENCE_20260914.md` proves ambient
   square COV for a Borel subcell, but not normal-fibre disintegration.
4. `G2_ACTUAL_PHYSICAL_CHARGE_PRELUDE_EVIDENCE_20260914.md` proves a local
   F-derived rectangle mass-to-its-own-slice-charge inequality, not an
   allocated-cell inequality.
5. `G2_SAME_CELL_CANONICAL_COAREA_BLOCKER_20260914.md` records finite-head
   allocated-slice bookkeeping. Its required per-cell charge inequality is
   still a premise, rather than a theorem.
6. `G2_2_CANONICAL_SLICE_TAIL_TRANSFER_EVIDENCE_20260914.md` proves uniform
   tail transfer conditional on that same-cell inequality. It does not prove
   the premise.
7. `G1_2_COMPACT_CORE_PHYSICAL_RECTANGLE_FINITE_COVER_EVIDENCE_20260914.md`
   proves finite compact/Borel F-derived rectangle covers of compact literal
   stratum cores. It does not cover an ambient allocated source head.
8. `G2_2_RELATIVE_NORMAL_FIBRE_HAUSDORFF_COAREA_BLUEPRINT_20260914.md`
   retires the false arbitrary-Borel own-zero-section inequality by an
   explicit empty-section counterexample and identifies section-controlled
   measurable redistribution as its necessary predecessor.
9. `G1_2_FINITE_CORE_RESTRICTED_REDISTRIBUTION_AUDIT_20260914.md` derives a
   finite Borel rectangle-owned decomposition of only the restricted region
   `H ∩ ⋃ R_j`; it proves neither the full-head reassembly nor charge control.
10. `G2_2_PRODUCT_SECTION_DOMINATION_EVIDENCE_20260914.md` proves the generic
    ENNReal product-envelope inequality once a redistributed coordinate piece
    satisfies `B ⊆ N ×ˢ T0`; it proves no such physical redistribution.

These facts remove local measurability and conditional bookkeeping work.
They do not remove the global G2-1 geometry, the G2-2 physical-charge
transfer, or the G2-3 general posterior limits.

## Earliest admissible next atom

The finite source-head Borel intersection/reassembly atom and the supplied-
cover finite rectangle refinement are now kernel-checked in
`P2NSRSFiniteSourceHeadRefinement.lean` and
`P2NSRSFiniteSourceHeadRectangleRefinement.lean`; their evidence is
`G1_2_FINITE_SOURCE_HEAD_REASSEMBLY_EVIDENCE_20260914.md` and
`G1_2_FINITE_SOURCE_HEAD_RECTANGLE_REFINEMENT_EVIDENCE_20260914.md`. The
compact-core finite-cover extraction is also passed, but deliberately covers
only zero-fibre points. The next earliest admissible atom is therefore:

> Derive a measurable ambient allocation redistribution whose pieces satisfy
> the passed section-domination premise and use each literal charge once.

The passed generic inequality has no NSR-S allocation conclusion. The
remaining redistribution must have exact reassembly and single-use charge
accounting, then be combined with physical COV, a normal Gaussian envelope,
and Hausdorff identification. This ordering is required because a coarea
calculation on overlapping rectangles cannot be charged to the single
canonical `G_q` budget, and an allocated cell can have empty own zero trace.

The same-radius compact/Borel/chart geometry and compact-core extraction are
now exported in `G2_ACTUAL_PHYSICAL_CHARGE_RECTANGLE_GEOMETRY_EVIDENCE_20260914.md`
and `G1_2_COMPACT_CORE_PHYSICAL_RECTANGLE_FINITE_COVER_EVIDENCE_20260914.md`.
The remaining obstacle is ambient redistribution, not a repetition of local
geometry or compactness.

## Status inconsistency found

There is no G2-1/G2-2/G2-3 parent-status conflict: each current gate source
marks all three `in_progress`.

There is one adjacent stale aggregate statement: `05_execution_ledger.md`
states at its 2026-09-14 reconciliation update that “G1-1/G1-2 ... remain in
progress,” while its authoritative G1-1 row, the final gate checklist, and
the current 00->05 reconciliation mark G1-1 `passed` after the Ievlev v1
recovery. This is a documentation inconsistency only; it neither affects a
G2 parent status nor supports any promotion.

## Evidence basis

`FINAL_GATE_CHECKLIST_20260912.md`, `05_execution_ledger.md`,
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md`,
`G2_GLOBAL_FIBRE_COAREA_BRIDGE_BLOCKER_EVIDENCE_20260913.md`,
`G2_SAME_CELL_CANONICAL_COAREA_BLOCKER_20260914.md`,
`G1_2_G2_2_CONDITIONAL_BRIDGE_COMPOSITION_AUDIT_20260914.md`, and the
2026-09-14 atom evidence named above were reconciled for this audit.
