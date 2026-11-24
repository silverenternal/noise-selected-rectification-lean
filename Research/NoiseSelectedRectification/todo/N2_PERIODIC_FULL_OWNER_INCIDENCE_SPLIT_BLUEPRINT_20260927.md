# Periodic full canonical owner incidence: sheet and isolated split (2026-09-27)

Status: proved in `N2PeriodicFullCanonicalOwnerIncidenceSplit20260927.lean`;
focused Lean and printed axiom audits pass (only `propext`,
`Classical.choice`, `Quot.sound`).

The preceding sheet-zero theorem charges the actual canonical selected cells
near boundary-owner zero points on `y=0` in one rank-one Gaussian prior tube.
The full owner trace also contains isolated zero points `(n,1)`, so split each
trace into its intersections with `y=0` and `y≠0` while retaining the **same
canonical selected cell** in both incidence unions.

The explicit periodic zero-fibre equation implies every off-sheet zero has
`y=1`. Therefore, for a physical tube radius below `1/2`, every point near
the isolated owner trace has `y>1/2` and lies outside the literal P1 sheet
tube. This is a set inclusion, independent of how many canonical selected
cells or owner labels overlap. Bound its actual Gaussian-prior likelihood
integral by the full `periodicSheetTubeᶜ` integral. The existing P1 theorem
proves that full complement is `o(epsilon)`; the exact NSR-S/P1 restricted
kernel transport preserves the original canonical selected set.

This proves isolated owner incidence is negligible after rank-one
normalization for any selected tail head, without assigning explicit-atlas
`epsilon²` coefficients to canonical selected cells. The mixed incidence
union then splits set-theoretically into sheet and isolated incidences; the
sheet part has an arbitrarily small prior-mass coefficient, while the
isolated part is controlled by true likelihood. The final theorem
`exists_eventual_periodic_fullOwner_incidence_likelihood_div_epsilon_lt`
sets tube radius equal to noise and proves `∃ N, ∀ᶠ ε>0, integral(full
canonical selected owner-incidence tube at radius ε)/ε < η` for each `η>0`.
The fixed-radius isolated theorem separately proves `o(ε)`.

A full selected Gaussian likelihood tail via this incidence route still
requires the matching-scale residual-to-incidence localization for these
canonical periodic sources; no such localization is inferred from mere
zero-trace proximity. The repository already has a separate concrete
periodic selected-tail theorem; this atom does not replace or generalize its
proof.
