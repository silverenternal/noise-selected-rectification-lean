# Geometric bridge batch: verified integration

The ten modules listed in `todo/G2_GEOMETRIC_BRIDGE_MODULES_20260913.json`
contain 40 explicit theorem declarations. They advance the actual
canonical allocation, varying-kernel normal Gram, actual inverse integral,
minimum-rank evidence floor and finite-head posterior selection obligations.
All are registered in Lake roots, trusted imports, required-module guards
and representative endpoint guards, including the actual data.normalGram
and reciprocal endpoints and actual normalized posterior measure endpoint.

## Verification

From the repository root, all ten final module targets passed Lake build:
`todo/N6_GEOMETRIC_BRIDGES_FINAL_BUILD_20260913.log` records exit 0 and
8783 dependency jobs. Normal-path OLeans were generated or rebuilt, including
the final fixed-pivot data endpoints and the final minimum-rank floor.
Each module also has its own successful focused check and axiom evidence.

The final command `lake env lean scripts/NSRTrustedBoundary.lean` passed:
`todo/N6_GEOMETRIC_BRIDGES_TRUSTED_CHECK_20260913.log` records **10384 VPSP
declarations** with transitive axioms restricted to propext, Classical.choice
and Quot.sound. The previous 10303-declaration audit is historical and is
not claimed to cover this new batch.

`python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/N6_GEOMETRIC_BRIDGES_COVERAGE_SNAPSHOT_20260913.json`
checks 60 ledger-cited Lean sources and 492 local sources in the trusted
import closure, with zero missing or uncovered citations. Its SHA snapshot
binds the final ledger, task JSON, checklist, trusted script and cited sources.
The final gate/path checks are in
`todo/N6_GEOMETRIC_BRIDGES_STATUS_CHECK_20260913.log`; git diff --check passes.

## Scope of new evidence

- The original reciprocal-grid source and allocated cell now have derived
  rank-power upper mass bounds. Actual finite-head reassembly and rescaled
  higher-rank suppression are proved. No summability of their constants is
  inferred from the existence of one constant per source.
- Full-output-rank Gram continuity permits changing kernels. Fixed-pivot
  Gram–Schmidt continuity also covers rank-deficient cells, and is now
  instantiated to data.normalGram and its reciprocal. Deficient-rank gluing
  across pivot cells remains unproved.
- Actual inverse normal DCT retains live Jacobian, moving prior and actual
  likelihood. It is a fixed tangent slice and compact normal truncation;
  tangent/Hausdorff integration and tails remain open.
- The inverse residual upper bound and actual live-density lower bound,
  combined with positive Haar/Gaussian rectangle integration on the same
  COV cell, give a genuine local rank-order evidence lower bound. The full
  evidence inherits it for a probability prior. The minimum derivative rank
  is derived and attained on a nonempty literal fibre; no evidence-floor
  premise or cell-limit premise is introduced.
- The existing normalized posterior measure now assigns vanishing mass to
  any fixed finite canonical head whose base ranks exceed an actual stratum
  point's rank. The exact measure-to-ratio identity is checked. This does
  not interchange a finite-head limit with an infinite union.

Independent agents reviewed the moving-kernel Gram proofs and the common
COV/rectangle/residual/density lower-bound chain. Their exact semantic
findings are recorded in the corresponding evidence notes and
`todo/G2_MOVING_KERNEL_GRAM_SEMANTIC_REVIEW_20260913.md`.

The parent 00→05 gates retain their states: G1/G2 in_progress, G3/G4 blocked,
N6 pending. The one intrinsic G_q countable physical tail, exact
Hausdorff/coarea coefficient, full posterior limit and subsequent uniform
PDE/OU results remain required. This batch removes several genuine
upstream premises but does not assert completion of the whole project.
