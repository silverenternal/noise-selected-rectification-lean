# R7 critical-root to h/g cutoff bridge — evidence (2026-09-24)

`R7CriticalEscapeRootCutoffBridge20260924.lean` registers:

- `criticalEscapeG_log_one_add_eq_two_mul_L_of_scalar_root`;
- `criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale`.

They combine the pre-existing critical phase-root equivalence with `exp_log`
on the explicitly nonnegative raw cutoff. The focused Lean check passed with
only `propext`, `Classical.choice`, and `Quot.sound` reported by `#print axioms`.

The second theorem retains the required coordinate-conversion hypothesis
`A = log (1+T)`. It can feed only the supplied-cutoff premise of
`R7CriticalEscapeHGCutoffSubstitution20260924`; it does not itself compose or
upgrade that density result.

## Registered replay

The registered module build passed with 8,861 jobs. The full trusted-boundary
check examined 14,647 `VPSP` declarations and reported no `sorry`, custom
axiom, or `opaque` source. Coverage reported 547 cited Lean sources, 1,190
sources in the local import closure, 0 missing, and 0 uncovered. `git diff
--check` passed. The recorded snapshot is
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_root_cutoff_bridge.json`, SHA-256
`4c4ff2479cfc31c8b457afe24298790a15ea433d7e115e3fe45a2706f1e9743d`.
