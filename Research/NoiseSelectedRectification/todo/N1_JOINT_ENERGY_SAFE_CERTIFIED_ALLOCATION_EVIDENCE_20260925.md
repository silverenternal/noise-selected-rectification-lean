# N1 joint energy-safe certified allocation — 2026-09-25

Scope: second-stage `N1/G2` only.

Module:

- `N1JointEnergySafeCertifiedAllocation20260925.lean`

The theorem `exists_jointEnergySafeCertifiedAllocation` constructs one
`CertifiedRadiusAnchoredSliceAllocation A` and one owner map and returns:

- an actual `HasStrengthenedFiniteNoiseCells data hclean A owner` witness,
  including centre ownership, a valid finite pivot at every centre, and
  strengthened inverse geometry on `A.radius i`;
- an actual `HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner`
  witness.  Its `energy_safe_geometry` field says every physical inverse
  image of the full retained raw rectangle belongs to the closed ball of
  radius `energySafeStrengthenedRadius` around the centre;
- `HasExactOwnedPrincipalCells data hclean stratumDim A owner` for the same
  literal tangent and ambient cells;
- `HasEnergySafeCertifiedRadii data hclean A`, namely
  `A.radius i <= 1` and
  `A.radius i * (||A.center i|| + 1) <= 1` for every cell.

Construction:

1. For each zero-fibre centre choose the all-measurable-subcell area radius,
   weighted-area radius, the radius returned by
   `exists_energySafeStrengthenedInverseRectangleGeometry_weightedLimit`, a
   canonical finite pivot, and the reciprocal centre-energy cap.
2. Take their finite minimum before selecting the owned ambient window.
3. Run the countable cover and disjointification once.
4. Define each tangent cell using that common minimum radius and the preimage
   of its literal disjoint ambient zero-fibre cell.

Thus no theorem transports data between two independently selected
allocations.  Exact area, weighted area, physical-image energy-safe geometry,
pivot and numerical radius inequalities all reduce by closed-ball
monotonicity to the same cell.  The ordinary strengthened witness is then
obtained by the checked forgetful map
`HasEnergySafeStrengthenedFiniteNoiseCells.toStrengthened` without changing
the allocation or radius.

The numerical inequalities on the coordinate radius alone do **not** imply
that `Xi` maps the rectangle into the energy-safe physical ball.  That fact is
supplied separately by the retained `energy_safe_geometry` field; this is the
field needed by the `exp 2` relative-multiplier theorem.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N1JointEnergySafeCertifiedAllocation20260925.lean
```

passed.  Both printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; neither has `sorryAx`.

The coordinate-radius caps alone would not prove physical energy safety. The
constructor separately retains the actual physical-image energy-safe geometry
obtained from the energy-safe rectangle existence theorem. Thus the joint
exact-owned/energy-safe allocation producer is closed at this scope.
