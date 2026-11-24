# N6 comparator/source mismatch audit (2026-09-26)

## Finding

`P2_N0_COMPARATOR_MATRIX.md` is a valid N0 theorem-target screen, but it is
not yet the N6 final comparator gate.  The matrix explicitly tests the
provisional NSR-S target in `P2_INDEPENDENT_CLAIM.md` and records negative
implication directions.  It does not cite a completed N3/N6 theorem statement,
nor can it test the hypotheses that are still missing from the physical
cell/image and same-allocation posterior assembly interfaces.

The current N6 source graph therefore has a concrete source/claim mismatch if
the N0 matrix is read as final evidence: its rows are target-level comparator
records, while N6 acceptance requires a line-by-line replay against the exact
verified theorem, including all integrability, compactness, stratification,
and target-measure assumptions.  No exact verified theorem exists while
`N3_FIXED_CELL_PHYSICAL_CALLER`, common physical-tail domination, and final
posterior reassembly remain blocked.

## Required disposition

1. Keep N0's comparator matrix as a completed, scoped negative screen.
2. Keep N6 `pending` and `N6_FINAL_THEOREM_COMPOSITION` `blocked`.
3. On closure of the N3/N4 composition, create a new versioned comparator
   replay whose rows cite the final theorem declaration and its Lean source
   dependencies; do not silently reuse this target-level matrix as that gate.
4. If a completed theorem is weaker or stronger than the target, update
   `P2_INDEPENDENT_CLAIM.md` and rerun the four implication directions before
   making any novelty statement.

## Evidence checked

- `P2_N0_COMPARATOR_MATRIX.md` (target-level four-way screen; its own rule
  says that it is not historical-firstness evidence).
- `P2_INDEPENDENT_CLAIM.md` (provisional target, not a proved theorem).
- `todo/N6_SOURCE_GATE_AUDIT_20260926.md` (N6 pending on physical cell/gap
  transport and same-allocation composition).
- `todo/N6_SOURCE_GATE_DEPENDENCY_AUDIT_20260926.md` (same blocked edges).
- `todo/N3_CELL_PRODUCER_SCAN_EVIDENCE_20260926.md` (no producer currently
  supplies the missing per-cell physical certificates).
- `todo/N2_FIXED_SLICE_COV_HAUSDORFF_TRANSPORT_BOUNDARY_20260926.md` (ambient
  square-COV and intrinsic slice budgets are not a generic physical bridge).

This audit is a boundary record only.  It adds no theorem, no comparator
implication, and no historical-priority claim.
