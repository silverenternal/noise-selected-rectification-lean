# R7 escape base-reference `L¹` transport — evidence

**Artifact:** `R7EscapeL1BaseTransport20260924.lean`

For `A > 0`, `integral_norm_escapeInverseDensity_sub_eq` proves that the real
`L¹` discrepancy of any two measurable square/sign densities equals that of
their a.e.-inverse escape representatives under the exact checked base CoV.
It uses `integral_map` after `R7TaggedLocalEscapeCOV20260924.global`, then
the a.e. factorization certificate to replace the pullback density.

`integral_norm_escapeInverseDensity_D_sub_Q_toReal_le` combines this equality
with `R7NormalMarginalToReal20260924` and proves the actual D/Q escape-density
discrepancy is bounded by the full tagged-coordinate real-density discrepancy
under literal `A > 0` and positive selected-head mass premises.  It is a
common-reference density inequality, not conventional/setwise TV, Scheffé,
scale/cutoff alignment, or a manuscript convergence claim.

Registration replay passed: trusted boundary 14,462 VPSP declarations; shell
and diff checks passed; coverage 537 cited / 1,147 closure / 0 missing / 0
uncovered. Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_escape_l1.json`,
SHA-256 `3b8367b343f03e4f48f006438ae6bb2a57e6bdba7001a5257c0ae7adc9381a79`.

The same module now proves
`tendsto_integral_norm_escapeInverseDensity_D_sub_Q_critical_succ_zero`:
under the existing nonnegative critical-root successor hypotheses and fixed
`A > 0`, the named escape-reference D/Q inverse-density real `L¹` integral
tends to zero.  The proof multiplies the checked tagged half-`L¹` limit by two,
uses the new escape upper bound, and applies `squeeze_zero`.  This remains a
named-reference density limit, not conventional/setwise TV or Scheffé.

Final limit replay: 14,463 VPSP declarations; shell and diff checks passed;
coverage 537 / 1,147 / 0 / 0. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_escape_limit.json`, SHA-256
`39cf7bf2a8a1db8f01e398743860b531fb61a37174458e32f1d7dd8d18968ec5`.
