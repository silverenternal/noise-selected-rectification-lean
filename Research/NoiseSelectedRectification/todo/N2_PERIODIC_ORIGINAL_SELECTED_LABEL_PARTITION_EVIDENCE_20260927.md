# N2 periodic original selected-label likelihood partition (2026-09-27)

`N2PeriodicOriginalSelectedLabelPartition20260927.lean` proves five theorems on the **original** `nearLevelCanonicalAllocatedCell` family, conditional on the existing `HasCanonicalNearLevelNonescape` parameter used to construct that allocation:

1. `originalSelected_region_eq_sheet_union_isolated` identifies its complete selected region with the sheet- and isolated-labelled subunions.
2. `originalSelected_sheet_disjoint_isolated` proves the two subunions are disjoint, even if their unselected raw source balls overlap.
3. `originalSelected_likelihood_eq_sheet_add_isolated` reassembles actual Gaussian-prior likelihood on those same selected cells exactly.
4. `originalSelected_sheetLabel_in_sheetTube_likelihood_le` bounds the sheet-labelled intersection with the literal sheet tube by `standardGaussianNormalizingConstant 2 * ε * periodicSharpSheetGaussianBudget`, with no factor for the countable number of cells.
5. `originalSelected_likelihood_le_sheet_plus_isolated_plus_offSheet` combines the actual isolated-labelled `O(ε²)` source charge with this sheet charge. Its remaining term is precisely the actual whole likelihood outside the literal sheet tube, already proved `o(ε)` in `N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.periodicPlane_sheetTube_compl_likelihood_div_epsilon_tendsto_zero`.

This gives a same-allocation first-order upper envelope with a finite explicit leading bound. It does **not** identify any original selected-cell coefficient with intrinsic zero-section `G_q`, give all-cell rank-dependent coefficient limits, or construct the still-assumed canonical nonescape certificate. The literal off-sheet remainder is retained in the finite-noise inequality; `o(ε)` is an asymptotic fact, not an asserted `O(ε²)` estimate.

Verification: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedLabelPartition20260927.lean` exited 0. The five `#print axioms` outputs contain only `propext`, `Classical.choice`, and `Quot.sound`.
