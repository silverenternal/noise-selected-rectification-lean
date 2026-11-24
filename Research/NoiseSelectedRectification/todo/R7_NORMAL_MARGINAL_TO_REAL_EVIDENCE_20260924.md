# R7 normal-marginal ENNReal-to-real evidence

**Artifact:** `R7NormalMarginalToReal20260924.lean`

`ae_toReal_lintegral_prod_right_eq_integral_toReal` proves that finite total
ENNReal product mass makes `toReal` commute almost everywhere with integrating
out the right coordinate.  It uses `ae_lt_top`, `lintegral_prod`, and
`integral_toReal`.  The module instantiates this for both actual R7 densities
D and Q (the latter under positive selected-head raw mass), then proves
`integral_norm_taggedNormalMarginal_D_sub_Q_toReal_le`: the actual D/Q normal
marginal discrepancy over `r7TaggedSquareSignReference` is bounded by the
already checked full tagged-coordinate real-density discrepancy.

This is a base-reference inequality. It does not yet transfer its left side
through the escape coordinate, nor prove conventional/setwise TV, Scheffé, or
a manuscript limit. `#print axioms` lists only standard Lean foundations.

Registration replay passed: 14,457 VPSP declarations; shell check and
`git diff --check` passed; coverage 537 cited / 1,146 import closure / 0
missing / 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_normal_toreal.json` SHA-256:
`c97b2db505570a827ee66b242f58c89395d355fb0f2cded98f20f2879a21b176`.
