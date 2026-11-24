# N3 literal cell COV plus uncovered energy gap (2026-09-26)

File: `Research/NoiseSelectedRectification/P2N3LiteralCellCOVGapComposition20260926.lean`.

`literalPromotedCell_likelihood_le_liveCOV_add_gap` partitions the **same literal
allocated cell** into `cell ∩ Xi '' C` and `cell \ Xi '' C`. It applies the actual
Gaussian-prior, live-Jacobian local COV comparison to the covered part and the
generic probability-prior energy-gap integral bound to the uncovered part. Its
conclusion retains the explicit positive term
`exp (-(choose hnonescape ^ 2 / (2 * ε ^ 2)))`.

The crucial geometric premise is only
`∀ z ∈ cell \ Xi '' C, choose hnonescape ^ 2 ≤ residualEnergy data z`.
It is **not** the invalid containment `cell \ Xi '' C ⊆ allocatedRegionᶜ`:
because `cell ⊆ allocatedRegion`, that containment would force the remainder
empty. It is also **not** a claim about the complement of `Xi '' C` in all of
ambient space. The premise has not been derived from F-side geometry, and may
fail when a chart misses a zero-residual point in this cell.

`literalPromotedCell_likelihood_le_scaled_physical_image` consumes an explicit
rank/epsilon allocation budget
`liveCOV + exp(gap) ≤ (c * ε ^ rank) * physicalImageIntegral.toReal` to produce
the exact same-cell `hraw` premise required by
`P2N3LiteralPosteriorPhysicalCellMassBridge20260926.literalPosterior_cell_mass_le_physical_image_integral`.
With that bridge's independent full-evidence floor and finiteness of the
physical integral, the literal posterior cell bound follows. The budget and
floor are caller obligations, not outputs of this file; the gap was not
silently discarded or absorbed without an inequality.

`literalPosterior_cell_mass_le_physical_image_of_COV_gap` performs this final
application of the existing posterior bridge in Lean, with the same `n`,
`rank`, `ε`, `c`, prior, chart, and physical image integral.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/P2N3LiteralCellCOVGapComposition20260926.lean
exit 0
literalPromotedCell_likelihood_le_liveCOV_add_gap: [propext, Classical.choice, Quot.sound]
literalPromotedCell_likelihood_le_scaled_physical_image: [propext, Classical.choice, Quot.sound]
literalPosterior_cell_mass_le_physical_image_of_COV_gap: [propext, Classical.choice, Quot.sound]
```

Execution-ledger entry for integration: Added a kernel-checked same-cell
likelihood COV plus explicit uncovered-energy-gap composition, and a
rank/epsilon-budgeted raw and normalized physical-image bound. Still open: prove the
cell-specific uncovered energy gap and live-COV/physical allocation budget
from F-side geometry, and provide the genuine evidence floor before using the
existing posterior bridge. This does not close generic N3 or N6.
