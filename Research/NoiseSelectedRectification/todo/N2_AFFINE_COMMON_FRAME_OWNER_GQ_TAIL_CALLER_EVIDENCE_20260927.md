# N2 affine common-frame owner-`G_q` tail caller evidence (2026-09-27)

## Scope

`N2AffineCommonFrameOwnerGqTailCaller20260927.lean` applies the reusable
`N1IntrinsicGqFiniteFamilyTailConsumer20260927` to the affine certified physical
coefficient sequence, using a singleton (`Unit`) observable family.  Under an
explicit cellwise comparison

```text
(affineCertifiedPhysicalCoefficient A i).toReal
  ≤ (4 * sqrt (2*pi)) * intrinsicGqCellMass mu gq cell i
```

for every allocated cell, one common tail index makes the coefficient tail less
than any positive `eta`.

The module also re-exports the already-proved finite-head owner budget.  That
finite-head bound controls only sums over finite subsets and is deliberately
not used to manufacture the displayed cellwise comparison.  Thus this caller
is an affine-specific conditional bridge and does not close generic physical
transport, coarea/Hausdorff identification, nonlinear `G_q` domination, or N6.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2AffineCommonFrameOwnerGqTailCaller20260927.lean
```

passes.  The printed theorem axioms are restricted to `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom is present.

The caller's only geometric input is `hcoeff_le`; the finite-head theorem is
separate, so the affine owner-budget result is not overstated as a tail or
cellwise result.
