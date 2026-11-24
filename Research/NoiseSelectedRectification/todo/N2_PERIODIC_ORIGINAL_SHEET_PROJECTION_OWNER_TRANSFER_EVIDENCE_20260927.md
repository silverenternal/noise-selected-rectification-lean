# N2 original selected sheet projection owner transfer (2026-09-27)

`N2PeriodicOriginalSheetProjectionOwnerTransfer20260927.lean` proves two theorem-level facts for the original periodic least-grid source allocation:

- `originalSelectedSheet_projection_has_earlier_sheet_owner`: a point of a sheet-centred disjointified selected cell projects vertically to a point of an actual sheet-labelled allocated zero-slice cell with index `k ≤ n`.
- `originalSelectedSheet_inverse_projection_has_earlier_sheet_owner`: the same statement for the actual inverse point appearing in `originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius`.

The proof uses the existing same-source ball projection theorem, and then resolves the first-hit disjointification explicitly. The projection need not stay in cell `n`: an earlier source can capture the zero-slice point while the off-fibre point remains in cell `n`. The result therefore provides earlier-owner incidence, not same-index ownership, a change-of-variables formula, or an integrated all-cell `G_q` budget. The remaining quantitative bridge must control the multiplicity and pushforward of projected images from different selected charts.

Focused verification: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSheetProjectionOwnerTransfer20260927.lean` passed. Both printed axiom sets are exactly `propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or added axiom is used. This file is not yet registered in the main `lakefile.lean` aggregate; the root integrator owns that registration and the global replay.
