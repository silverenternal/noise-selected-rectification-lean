# G2-2 allocation-to-budget bridge evidence (2026-09-13)

Added `P2NSRSAllocationBudgetBridge.lean`.  The theorem specializes the
rescaled Gaussian cell budget to every existing
`nearLevelCanonicalAllocatedCell`, using its checked measurable-set theorem.
The only new geometric obligation is the explicit family of hypotheses
`hcell_localized`; the owner label and disjointness do not imply this
localization.  The intrinsic comparison `hbase_le` is likewise explicit.

Focused verification (run from the repository root, where the `Research`
Lake target is in the import path) succeeds:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocationBudgetBridge.lean \
  -o /tmp/P2NSRSAllocationBudgetBridge.olean
```

The command exits 0 and `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound`, according to the later
focused verification recorded here. The retained historical log
`todo/G2_2_ALLOCATION_BUDGET_BRIDGE_CHECK_20260913.log` instead records a
real missing dependency artifact:
`.lake/build/lib/lean/Research/NoiseSelectedRectification/P2RescaledGaussianCellBudget.olean`.
That initial failed check and the later successful recovery are distinct
evidence. The failure log does not establish a working-directory cause;
the earlier assertion that the failure was solely a cwd error and not an
OLean limitation was unsupported. Reproduction should ensure the dependency
OLean exists and use the repository-root command above.

Status: supporting conditional interface; G2-2 remains `in_progress`.
