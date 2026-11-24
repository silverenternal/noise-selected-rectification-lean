# N2 periodic sharp-rate physical selected-sheet budget (2026-09-27)

**State:** passed physical likelihood budget on the original selected
allocation's sheet intersections. The generic common `G_q` majorant and
epsilon-dependent physical transport gates remain open.

The new Lean module `N2PeriodicSharpSheetSelectedBudget20260927.lean` reuses
the previously proved exact COV `h = εu` and true nonlinear bound on the
literal periodic sheet tube. With

`M = sqrt(π/(1/2)) sqrt(π/(1/8))`,

it proves, for every `ε > 0`,

`∫_{sheet tube} prior × likelihood ≤ ε M`.

For the **same original canonical selected cells** `C_n`, pulled back by
`pairToPlane` into the true physical pair coordinates, it also proves

`Σ_n ∫_{C_n ∩ sheet tube} prior × likelihood ≤ ε M`.

The proof checks measurability and pairwise disjointness of those literal
intersections and uses countable integral reassembly. No index-wise factor
`M`, alternate atlas, or intrinsic `G_q` coefficient appears. The rate `1/4`
in the residual energy, corresponding to `exp(-u²/8)`, is optimal on the
whole tube by `N2PeriodicSharpPhysicalNormalRate20260927.lean`.

**Exact residual gap:** a single finite bound on the entire countable sum
does not imply that the late-index sum is arbitrarily small uniformly as
`ε → 0`. The periodic selected-tail theorem in
`N2PeriodicSelectedPhysicalTailNSRSTransport20260927.lean` obtains that
additional property through compact-core localization and the same genuine
physical likelihood; its `hnonescape` premise remains explicit. Neither
statement supplies the generic selected inverse-image COV or the uniform
same-cell live-Jacobian/zero-section `G_q` comparison. In particular, this
`M` is an integrable *likelihood envelope*, not the claimed exact evidence
coefficient and not the closed-grid intrinsic `G_q` charge.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicSharpSheetSelectedBudget20260927.lean
exit 0; both printed axiom sets: [propext, Classical.choice, Quot.sound]
```
