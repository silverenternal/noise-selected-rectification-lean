# N1 finite-dimensional tube COV atom — evidence (2026-09-12)

## Command

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P1FiniteDimensionalTubeJacobian.lean \
  -o /tmp/P1FiniteDimensionalTubeJacobian.n1.olean
```

Exit status: **0**.

The module's declaration checks print:

```text
VPSP.P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
  depends on axioms: [propext, Classical.choice, Quot.sound]
VPSP.P1FiniteDimensionalTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` occurs.  The result is a reusable square COV atom, not the
missing nonlinear fixed-level Hausdorff/coarea bridge; G2-1 therefore remains
`in_progress`.

## Cross-check of adjacent fixed-slice atoms

Focused checks of `P2NSRSFixedLevelSlice.lean`,
`P2NSRSFixedLevelHausdorffBounds.lean`, and
`P2NSRSNormalInverseVolume.lean` also exit 0 with the same trusted boundary.
They establish compact owned tangent cells, metric/Hausdorff two-sided bounds,
Jacobian-window integrability, and the linear normal inverse coefficient.
Their missing combination is precisely the nonlinear injective area identity
and countable physical-cell assembly, so no gate promotion is claimed.
