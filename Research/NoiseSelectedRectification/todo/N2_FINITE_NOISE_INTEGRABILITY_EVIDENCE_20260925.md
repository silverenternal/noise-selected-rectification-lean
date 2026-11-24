# N2 finite-noise integration/reassembly evidence

The pure-dimensional N1 route now supplies the finite-noise prerequisite for
the N2 promoted allocation:

* `certifiedFiniteNoiseMass_le_pureDimensionalRankFactor` gives the exact
  same-allocation cell estimate;
* `tsum_certifiedFiniteNoiseMass_le_pureDimensionalGlobalBudget` performs the
  rankwise reassembly against the single intrinsic `G_q` budget;
* `exists_jointAllocation_pureDimensionalFiniteNoise_ne_top` proves the total
  finite-noise mass is not top under the explicit closed-grid budget.

These statements are finite-noise integrability results.  They do not prove
small-noise cell limits, evidence floors, or bounded-Lipschitz convergence.

Validation:

```text
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output todo/coverage_snapshot_20260925_after_pure_dimensional.json
python3 scripts/NSRPhase00_01Audit.py --output todo/phase00_01_snapshot_20260925_after_pure_dimensional.json
```

The aggregate build passed with 10,106 jobs.  The trusted boundary reports
18,082 declarations.  Coverage reports 597 cited Lean entries, 1,456 local
sources in the import closure, and zero missing or uncovered citations.
