# N2 constant fibre-card physical `G_q` instance evidence (2026-09-25)

`N2NSRSPhysicalGqConstantFibreCardInstance20260925.lean` instantiates
`N2MultiplicityWeightedGqBudget20260925.tsum_le_constant_owner_budget_of_fiber_card`
to the actual NSR labelled physical zero-slice family.

The theorem
`VPSP.N2NSRSPhysicalGqConstantFibreCardInstance20260925.tsum_allocatedStratumSlice_gq_lintegral_le_constant_owner_budget`
assumes:

- a common Hausdorff dimension certificate for all literal strata;
- a uniform `C : ℝ≥0∞` bound on the counting mass of every allocation-label
  fibre;
- the existing cellwise physical-zero-slice `G_q` bound.

It concludes

```text
∑' n, physicalSliceGqMass n
  ≤ C * (∑' alpha, intrinsicStratumGqMass alpha).
```

The fibre-card premise is written against the actual
`nearLevelCanonicalAllocationLabel` map and is not inferred from physical
cell disjointness. Thus this closes an NSR consumer for an externally supplied
uniform incidence bound; it does not produce such a bound, close off-fibre
likelihood transport, or prove the generic physical `Spec`.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N2NSRSPhysicalGqConstantFibreCardInstance20260925.lean
```

The declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
