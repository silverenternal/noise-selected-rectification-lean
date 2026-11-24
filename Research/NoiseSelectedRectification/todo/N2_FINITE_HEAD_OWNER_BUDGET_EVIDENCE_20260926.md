# N2 finite-head owner budget evidence (2026-09-26)

`N2FiniteHeadOwnerBudget20260926.lean` proves
`finset_sum_le_card_mul_owner_tsum`. For any finite head, labelled slice mass
is bounded by the head cardinality times the total owner budget, with no label
injectivity assumption. The factor is explicitly head-dependent; it is not a
uniform countable multiplicity bound and cannot close the global N2 tail.

Validation: `lake env lean Research/NoiseSelectedRectification/N2FiniteHeadOwnerBudget20260926.lean`.
