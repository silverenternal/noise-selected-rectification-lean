# Generic canonical retraction-to-owner bridge (2026-09-27)

Status: local bridge proved and focused Lean/axiom audit passed. This is a local physical-geometric bridge, not
an assertion that the intrinsic `G_q` budget equals a likelihood coefficient.

## Exact minimal additional geometry

For the actual canonical source `U_n` and selected cell `S_n`, provide one
physical map `P` defined at least on each `S_n` such that:

1. `P(z)` lies in the **same source** `U_n` whenever `z ∈ S_n`;
2. `P(z)` lies in the literal zero fibre of `F`;
3. `dist z (P z) ≤ κ ‖F(z)-y₀‖` for a nonnegative constant `κ`.

Source preservation is essential: zero-fibre proximity alone does not say
which selected owner can receive the point. The error bound is the missing
matching-scale input; mere closure occupancy gives only a cell-dependent
fixed threshold.

## Atomic proof and output

Use the already proved least-index disjointification lemma. If `P(z) ∈ S_n`,
the projection is charged to the current selected zero slice. Otherwise,
`P(z) ∈ U_n \ S_n` has a strictly earlier selected owner. Therefore `P(z)`
belongs to `selectedBoundaryOwnerZeroTrace n` without invoking its frontier
piece. At `‖F(z)-y₀‖ ≤ t`, the metric error bound places `z` in the
`(κ+1)t` thickening of this exact incidence set. The extra `+1` makes the
strict thickening inequality valid at the closed sublevel boundary.

For the countable tail, one application of `measure_mono` charges the **single
union** of selected low-residual cells to the selected incidence tube. This
does not sum a repeated earlier owner's mass. It is a reusable F-side
occupancy prerequisite for the already existing one-time incidence charge
theorem; the quantitative measure bound remains an independent obligation.

## Boundary

The three projection hypotheses are geometric and may be checked for
orthogonal projections in a product normal frame or for a retraction given
by a quantitative inverse/metric-regularity theorem. They are not automatic
from `HasCleanStratumCompatibility`, the Taylor `G_q` integrand, or a finite
`G_q` total. The next coarea/owner-charge step needs a *verified* weighted
Jacobian/normal-strip estimate and overlap control for physical images.
No equality between intrinsic `G_q` and actual Gaussian coefficients is
assumed or concluded here.

## Checked Lean result

`N2GenericCanonicalRetractionOwnerCharge20260927.lean` proves the exact
projection-to-earlier-owner lemma, the `(κ+1)t` matching-scale inclusion,
the one-time measure comparison, and a corollary of the existing conditional
Gaussian-tail consumer. The latter removes its previously separate
matching-scale localization premise when the three projection facts hold;
it intentionally retains the physical incidence charge as an assumption.
Focused `lake env lean` passes, and all four printed declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.
