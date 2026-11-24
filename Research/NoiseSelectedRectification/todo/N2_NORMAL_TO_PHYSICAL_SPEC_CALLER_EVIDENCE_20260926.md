# Caller-facing normal-to-physical `Spec` consequences (2026-09-26)

`P2NSRSNormalToPhysicalSpecCaller20260926.lean` consumes the typed
`TransportCertificate` from `P2NSRSNormalToPhysicalSpecAdapter20260925.lean`
and exposes the three physical consequences used by downstream N2/N3 callers:

* `exists_finset_uniform_normalized_tail_lt_of_transport` obtains one finite
  head controlling all small-noise normalized cell tails;
* `restricted_cellBound_of_transport` propagates the physical `cellBound` to
  every subcell;
* `allocated_majorant_tsum_ne_top_of_transport` exposes the finite common
  majorant budget.

These are caller-facing wiring theorems.  They do not prove the missing
geometric certificate: `physical_dominates`, `covers`, and `summable` remain
explicit fields of `TransportCertificate`, and this generic adapter continues
to consume its explicit `cellBound` field.  In the newer G_q-specific route,
`N2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget_of_normalized_domination`
and `N2OwnerBudgetCOVCellBound20260926.image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget`
derive the analytic `cellBound` from normalized domination/COV plus the
repeated-label owner budget.  That specialized derivation does not supply the
generic transport certificate.  In particular, normal-coordinate DCT is not
promoted to a physical `Spec` without the remaining fields.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalToPhysicalSpecCaller20260926.lean
```

The focused build succeeds; the printed theorem axioms are only the standard
Lean kernel boundary (`propext`, `Classical.choice`, `Quot.sound`).
