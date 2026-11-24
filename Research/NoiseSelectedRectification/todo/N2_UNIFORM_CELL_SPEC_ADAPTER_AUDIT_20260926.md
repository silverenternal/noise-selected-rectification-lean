# N2 uniform cell budget / physical `Spec` adapter audit (2026-09-26)

The requested caller-facing construction is already present at the physical
`Spec` boundary.  `P2NSRSNormalToPhysicalSpecAdapter20260925` defines
`TransportCertificate.toSpec`; the certificate takes an explicit positive
`epsilonMax`, finite scale, physical cells and majorants, physical
`dominates`, finite majorant `summable`, and the physical `cellBound`.  It
constructs `P2NSRSPhysicalMajorant.Spec` without inferring any transport field
from normal-coordinate estimates.  The caller wrappers in
`P2NSRSNormalToPhysicalSpecCaller20260926` expose the resulting normalized
tail, restricted cell bound, and majorant `tsum` consequences.

The smaller `P2UniformCellIntegralBudget.Spec` has the exact abstract shape
needed for a uniform cell-integral budget: `epsilonMax`, `budget_finite`, a
noise-dependent `mass`, and `mass_le_budget`.  It supplies
`exists_finset_uniform_tail_lt` and
`normalized_cell_tail_le_budget_tail`, but it does not contain physical cells,
measures, chart transport, or a majorant.  Consequently it cannot by itself
construct the physical `Spec`; a caller must still provide the transport
certificate.  The new
`N2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget_of_normalized_domination`
and
`N2OwnerBudgetCOVCellBound20260926.image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget`
now discharge the analytic `cellBound` part once normalized physical
domination or normalized image-COV is supplied.  They do not supply physical
`dominates`, measurable transport, image identification, or the remaining
allocation-specific certificates.

## Verification

The existing adapter and callers were kernel-checked with:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalToPhysicalSpecAdapter20260925.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalToPhysicalSpecCaller20260926.lean
```

Both commands pass.  No new generic physical theorem is claimed here: the
missing bridge is an actual producer turning the normal/cell-integral budget
into the current NSR allocation's measurable physical cells,
`physical_dominates`, image/COV transport, and the remaining `summable` and
coverage certificates.  The analytic `cellBound` component is no longer the
missing part.  Until that producer is supplied,
`N2_NORMAL_TO_PHYSICAL_SPEC` remains blocked/conditional.
