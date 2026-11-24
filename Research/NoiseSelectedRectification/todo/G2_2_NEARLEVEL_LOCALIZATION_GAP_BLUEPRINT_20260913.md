# G2-2 near-level allocation localization gap blueprint (2026-09-13)

## Goal
Audit whether the canonical allocated cells `nearLevelCanonicalAllocatedCell` carry a proved inclusion in the literal radius sublevel set `smallRadiusSet rho c epsilon`, sufficient to instantiate `P2NSRSAllocationBudgetBridge` without an extra geometric hypothesis.

## Required implication
For arbitrary measurable `rho : NSRSAmbient d → ℝ`, `c, epsilon ≥ 0`, prove for every `n`:
```
nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆
  P1SmallRadiusIncidenceBudget.smallRadiusSet rho c epsilon
```

## Audit method
Inspect the definitions and exported lemmas of `P2NSRSNearLevelPhysicalAllocation`, `P2NSRSCanonicalPhysicalRegion`, and `P1SmallRadiusIncidenceBudget`; search for residual/radius inequalities or source-to-sublevel inclusions. Run a focused typecheck of the existing bridge.

## Success criterion
An exported theorem deriving the inclusion from NSR-S data alone, followed by a Lean instantiation.

## Failure criterion
If no theorem relates `rho` to residual near-level cells, record the inclusion as an explicit missing geometric premise. Do not add it as an unproved axiom or promote G2-2.
