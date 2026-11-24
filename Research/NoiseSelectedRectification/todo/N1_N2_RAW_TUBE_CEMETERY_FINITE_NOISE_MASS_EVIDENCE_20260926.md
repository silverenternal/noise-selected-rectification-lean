# N1 raw cemetery to named finiteNoiseCellMass (2026-09-26)

`N1N2RawTubeCemeteryFiniteNoiseMass20260926.lean` continues the exact physical-to-raw Hausdorff identity in `N1N2RawTubeCemeteryProductTransport20260926.lean`. `finiteNoiseCemeteryMass` is the literal N1 iterated `ℝ≥0∞` charge, with the raw cemetery indicator inserted in the normal section. It uses the same centre, radius, tangent cell, derived linear-product Haar factor, and norm of `rescaledRectangleIntegrand` as `N1GenericFiniteNoiseIntegratedCharge20260925.finiteNoiseCellMass`.

`finiteNoiseCemeteryMass_le_finiteNoiseCellMass` is unconditional: removing the cemetery indicator only increases the nonnegative inner `lintegral`. `ofReal_rawCemeteryIntegral_eq_finiteNoiseCemeteryMass` applies real-to-`ℝ≥0∞` conversion and reverse-order Tonelli, then removes the redundant tangent-cell restriction outside the cemetery's support. It requires (1) tangent dimension equals the derivative-kernel finrank, (2) integrability of the restricted real live-Jacobian density, and (3) measurability of its `ℝ≥0∞` cemetery indicator. The bare anchored allocation itself does not certify these analytic properties. The dimension premise is exactly the `HasExactOwnedPrincipalCells.dimension_eq` field when an exact owned-cell certificate is supplied.

`ofReal_physicalCemeteryNormalized_le_finiteNoiseCellMass` composes that Tonelli identity with `cemetery_physicalGaussian_eq_rawHausdorffIntegral`. Under the existing positive-noise/local-chart COV premises plus the above restricted-density conditions, it proves

```text
ENNReal.ofReal (physical Gaussian cemetery integral / epsilon ^ normal finrank)
  ≤ finiteNoiseCellMass on the same N1 cell.
```

This is a genuine per-cell bridge to the **named** N1 finite-noise budget, without a replacement weight or frozen Jacobian. The real/`ℝ≥0∞` step cannot be made unconditional from the current bare allocation: Lean's real integral is zero for a nonintegrable function, while the corresponding `lintegral` may be infinite. A finite full-cell budget plus suitable restricted-density measurability could discharge integrability in a later theorem. The global single-gap budget still needs physical image overlap control or a disjoint reassembly certificate; these per-cell inequalities cannot be summed without one.

Focused check from repository root:

```text
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N1N2RawTubeCemeteryProductTransport20260926.olean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryProductTransport20260926.lean
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryFiniteNoiseMass20260926.lean
```

Both checks passed. The three printed theorem audits in the new file list only `propext`, `Classical.choice`, and `Quot.sound`.
