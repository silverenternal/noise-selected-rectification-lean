# Actual selected-image rank-power bound (2026-09-26)

`N2SelectedCellRankPowerFromCurvedImage20260926.lean` proves that every
literal promoted cell has a derived finite constant `K_n ≥ 0` such that its
**true Gaussian-prior likelihood mass** is at most
`K_n ε ^ finrank(range (DF(base_n)))` for every ε>0. The proof begins with
the whole-cell selected inverse-COV integral inequality, takes the compact
closure of that exact selected coordinate image, and applies the existing
compact product-Gaussian scaling theorem to its derived Euclidean normal ×
tangent map. The latter controls all tangent sections of that compact image
by one finite tangent-projection volume. No strict Euclidean `Xi` agreement
or caller-supplied integrability is assumed.

The normal-rank power was **already** proved for the same allocated cell via
containment in a larger reciprocal-grid canonical source by
`P2NSRSCanonicalSourceRankBound.exists_canonicalAllocatedCell_mass_le_noise_pow_rank`.
This new theorem independently checks that the actual selected-image COV
route yields that exponent; it is not a new asymptotic order or a global
posterior theorem. Neither proof controls the countable weighted sum of
the cell constants. Fixed-cell limits, N1 `G_q` comparison, and the common
physical tail remain open.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellRankPowerFromCurvedImage20260926.lean`
exited 0. `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound`.
