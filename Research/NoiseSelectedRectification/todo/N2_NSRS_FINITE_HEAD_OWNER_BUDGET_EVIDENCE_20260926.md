# N2 NSR finite-head owner budget evidence (2026-09-26)

`N2NSRSFiniteHeadOwnerBudget20260926.lean` instantiates the abstract
finite-head owner bound on the actual NSR labelled physical zero slices. Under
the common Hausdorff-dimension certificate, every selected finite head is
bounded by its cardinality times the total intrinsic owner `G_q` budget, with
no label-injectivity premise.

The cardinality factor depends on the selected head and therefore does not
provide the uniform multiplicity estimate required for countable global tail
assembly.

Validation: `lake env lean Research/NoiseSelectedRectification/N2NSRSFiniteHeadOwnerBudget20260926.lean`.
