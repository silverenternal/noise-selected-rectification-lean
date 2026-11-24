# Original canonical selected isolated-label charge

Atomic dependency: `nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex`
keeps the selected cell in its original source; the isolated-label source
index is proved to be the corresponding literal root source; and
`originalIsolatedGridFullSource_likelihood_rankTwo` supplies the positive
whole-source budget. If an isolated-labelled canonical index could point to
a sheet source, or a selected cell were not contained in its indexed source,
the transfer would fail. These predicates are checked rather than assumed
as new fields.

`N2PeriodicOriginalSelectedIsolatedLabelCharge20260927.lean` connects the
full original isolated-root source likelihood budget to the **existing
disjointified near-level canonical allocation**.  The new subunion selects
only indices whose exported `nearLevelCanonicalAllocationLabel` is
`Sum.inr k`; each set is the original `nearLevelCanonicalAllocatedCell` at
that same index.  No cell is replaced by an explicit physical box.

The source-level theorem has no nonescape hypothesis: any canonical index
with isolated label `Sum.inr k` uses precisely the original least-grid
source at root `k`.  The actual allocated-cell theorem applies
`nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex`, so the
isolated-label selected subunion lies inside
`originalIsolatedGridFullSource`.  Monotonicity of the nonnegative genuine
residual-Gaussian likelihood integral transfers the checked full-source
bound: the selected isolated-label subunion has an explicit finite
`O(epsilon²)` budget for every positive noise.

The allocation's `hnonescape` and zero-fibre nonemptiness arguments remain
visible because they are required to construct the original selected cells.
The estimate adds no new nonescape assumption to the source-level budget.
It says nothing about sheet-labelled cells, the complete selected
allocation, or the selected-cell `G_q` Jacobian.
