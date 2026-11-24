# R7 critical escape h/g cutoff substitution — evidence

Source: `R7CriticalEscapeHGCutoffSubstitution20260924.lean`.

The module registers:

- `criticalEscapeHGDensity_eq_ofReal_h_dsoft_cutoff`.

It applies the established per-sign positive-carrier ENNReal identity
`criticalEscapeHGDensity_eq_ofReal_h_dsoft`, then rewrites its sole
`2 * L` occurrence with the explicitly supplied equation
`criticalEscapeG A = 2 * L`.  Its conclusion remains a pointwise internal
density formula and has no root producer or measure-level meaning.

Direct source verification passed on 2026-09-24:

```sh
lake env lean Research/NoiseSelectedRectification/R7CriticalEscapeHGCutoffSubstitution20260924.lean
```

The module's `#print axioms` output contains only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`; it contains no `sorry` or project axiom.
Registered-tree and full-boundary replay evidence is recorded separately after
registration.

After registration, the complete trusted-boundary and audit replay passed on
2026-09-24:

```sh
lake build Research.NoiseSelectedRectification.R7CriticalEscapeHGCutoffSubstitution20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_cutoff_substitution.json
git diff --check
```

The registered build completed 8,860 jobs.  The transitive trusted boundary
checked 14,637 VPSP declarations and the shell audit found no `sorry`, custom
axiom, or `opaque` source.  Coverage was 547 cited sources, 1,187 sources in
its local import closure, 0 missing, and 0 uncovered.  The snapshot hash is
recorded in the execution ledger.
