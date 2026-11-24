# Periodic mixed-codimension off-fibre audit (2026-09-26)

## Blueprint and scope

The target question is whether the existing F-side closed-grid `G_q`, whose
periodic sheet and isolated-root bounds are proved **on the zero fibre**,
already yields an epsilon-independent weighted inverse-Jacobian majorant on
each actual selected canonical chart image. The predecessor files are
`P2NSRSPeriodicSheetEnvelope.lean`, `P2NSRSPeriodicRootEnvelope.lean`,
`P2NSRSPeriodicPhysicalChargeBoundary.lean`, and
`N2SelectedCellOffFibreWeightedMajorant20260926.lean`. The failure gate is
pointwise off-fibre: a frozen normal rate or determinant bound must be
checked over the full selected source, not inferred from its zero section.

## New checked F-side atom

`N2PeriodicOffFibrePhysicalEnvelope20260926.lean` proves that, on the
literal **whole physical sheet tube** `|h| ≤ 1/2`, the true nonlinear
periodic residual energy obeys `E(s,h) ≥ h²/4`. Consequently its actual
unnormalized Gaussian prior times likelihood satisfies

```text
periodicPosteriorDensity ε (s,h)
  ≤ exp(-h²/(8 ε²)) * exp(-s²/2)   (ε > 0).
```

The tangent Gaussian uses absolute physical `s`; the bound is uniform in
noise and on the entire noncompact sheet tube. It is a physical-coordinate
majorant, not the canonical selected inverse-COV density.

The same Lean file proves two concrete off-fibre obstructions at the point
`(s,h)=(0,1/2)` of that tube:

* `E(0,1/2)=1/16 < 1/4`, whereas the zero-section frozen normal energy at
  `(0,0)` assigns the displacement the value `h²=1/4`. Thus the frozen
  Gaussian exponent cannot be transported to the whole tube without an
  explicit rate loss; its likelihood ratio grows exponentially as
  `ε ↓ 0`.
* The derivative of the true forward map in the vertical normal direction
  is **zero** at `(0,1/2)`. The zero-section normal Jacobian is positive, so
  its inverse bound cannot simply be extended over this physical tube.

These statements were checked by

```sh
lake env lean Research/NoiseSelectedRectification/N2PeriodicOffFibrePhysicalEnvelope20260926.lean
```

The command exits `0`; each printed theorem has only `propext`,
`Classical.choice`, and `Quot.sound`.

## Precise open selected-cell bridge

The boundary point is **not asserted to lie in any canonical selected cell**.
The selected source may exclude it. To instantiate the weighted
`selectedCell_likelihood_le_weighted_offFibre_charge` theorem for this
periodic witness, one must prove for each actual selected source, with
uniform constants suitable for summation: (i) which side of the nonlinear
normal fold it occupies, (ii) a positive lower bound for the actual square
chart determinant throughout that source, (iii) comparison of the true
residual with the rescaled normal chart coordinate, and (iv) a physical
tangent Gaussian envelope compatible with the same-allocation `G_q`
budget. The existing zero-section `G_q` bounds prove none of those
off-fibre statements by themselves. Thus the canonical whole selected-image
weighted majorant remains `blocked`; the physical tube envelope is a proved
middleware atom, not a substitute for it.
