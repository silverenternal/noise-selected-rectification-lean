# G2-2 near-level allocation localization gap evidence (2026-09-13)

The audit found no exported theorem deriving the required inclusion. `nearLevelCanonicalAllocatedCell` is defined by disjointifying open sources selected from `canonicalPhysicalRegion`; the available inclusion is only
`nearLevelCanonicalAllocatedCell ⊆ canonicalPhysicalRegion`. The radius function `rho` occurs only in `P1SmallRadiusIncidenceBudget.smallRadiusSet`, whose budget theorem explicitly requires the cell-to-sublevel inclusion.

The near-level allocation module proves measurability, pairwise disjointness, coverage of the residual near-level set, containment in `canonicalPhysicalRegion`, and a residual lower bound outside the allocated region. None of these statements compares source points with an arbitrary `rho` or with `c*epsilon`.

Focused check:
```
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocationBudgetBridge.lean
```
passes for the conditional theorem `allocatedCell_integral_le_rescaled_intrinsic_budget`; its hypothesis `hcell_localized` remains an explicit input. A search over allocation/canonical-region modules found no `smallRadiusSet` inclusion lemma.

Conclusion: localization is a genuine G2-2 geometric blocker. The bridge remains conditional and G2-2 stays `in_progress`.
