# N2 selected-image weighted off-fibre majorant (2026-09-26)

`N2SelectedCellOffFibreWeightedMajorant20260926.lean` proves two kernel-checked
statements with standard Lean/mathlib axioms:

* `integral_curvedImage_le_weighted_tangent_charge` integrates a full,
  epsilon-dependent density over a measurable curved normal × tangent image.
  If the entire image projects into a fixed tangent base `B` and the complete
  density is bounded there by `D · exp(-‖a-a₀‖²/(2ε²)) · G(t)`, the exact
  normal Gaussian scaling gives `D · ε^rank · GaussianMass · ∫_B G`.
* `selectedCell_likelihood_le_weighted_offFibre_charge` applies that estimate
  to the **actual** whole promoted physical cell. It uses the proved selected
  inverse COV, the selected curved image, and the derived linear Haar factor.
  Measurability and integrability of the selected inverse COV density on the
  transformed curved image are proved internally from the cell determinant
  floor and Gaussian bounds.

The coefficient `D` and tangent charge `G` can be fixed independently of
`ε`. The currently explicit caller premises are (1) containment of the entire
finite-noise selected image over the chosen tangent base, and (2) off-fibre
weighted inverse-Jacobian domination by `G`. Neither premise follows from the
zero-normal section area theorem or the affine zero-section `G_q` budget.
In particular, the result is a certified-class implication, **not** a proof
that the original N2 allocation or its affine witness satisfies these
finite-noise certificates. The affine `G_q` tail currently controls only the
literal zero-section derivative area.

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/N2SelectedCellOffFibreWeightedMajorant20260926.lean
```

Passed. Both printed theorem axiom lists are `[propext, Classical.choice,
Quot.sound]`; there is no `sorryAx`.
