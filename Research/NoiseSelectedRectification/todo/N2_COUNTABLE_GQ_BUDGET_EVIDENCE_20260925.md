# N2 countable `G_q` budget evidence (2026-09-25)

`N2CountableGqBudget20260925.lean` is kernel-checked.  The generic lemma
`tsum_le_owner_budget_of_injective` charges a countable family of nonnegative
slice masses to an owner budget when the label map is globally injective.  The
NSR theorem
`tsum_allocatedStratumSlice_gq_lintegral_le_owner_budget` applies this to the
labelled physical zero slices, retaining the common Hausdorff-dimension and
global-label-injectivity hypotheses.

This is a countable budget interface, not a generic promoted physical `Spec`:
the current allocation does not automatically provide global injectivity or
the remaining off-fibre transport assumptions.

Validation: `lake env lean Research/NoiseSelectedRectification/N2CountableGqBudget20260925.lean`.
