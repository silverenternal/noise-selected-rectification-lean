# G3 finite-noise energy domination evidence

Source: `P3FiniteNoiseEnergyDomination.lean`.
Blueprint: `todo/G3_ENERGY_DERIVATIVE_DOMINATION_BLUEPRINT_20260913.md`.
Check log: `todo/G3_ENERGY_DERIVATIVE_DOMINATION_CHECK_20260913.log`.

Four kernel-checked results now derive the finite-noise assumptions from energy
data:

- `norm_timeEnergyLikelihood_le_one`: nonnegative energy bounds likelihood by 1.
- `norm_timeEnergyLikelihoodDerivative_le`: positive noise and `|E'| ≤ A`
  imply likelihood derivative norm at most `A / (2 ε²)`.
- `integrable_and_integral_pos_timeEnergyLikelihood`: measurable nonnegative
  energy on a finite nonzero reference measure gives finite, positive evidence.
- `normalizedEnergyLikelihood_centered_and_continuousAt`: energy hypotheses,
  a locally uniform integrable envelope for `E'`, and bounded measurable test
  function give the centered normalized derivative, integrability of its
  source, strict evidence positivity, and continuity in time at the given point.

The final theorem applies `hasDerivAt_normalizedEnergyLikelihood_centered`
with the derived envelope. It does not assume evidence nonvanishing or
likelihood-derivative domination separately. The reference measure may, in
particular, be a nonzero finite Gaussian prior; no Gaussian moments or
energy-growth properties have been silently introduced.

Validation from repository root:

```
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P3FiniteNoiseCenteredSource.olean Research/NoiseSelectedRectification/P3FiniteNoiseCenteredSource.lean
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P3FiniteNoiseEnergyDomination.olean Research/NoiseSelectedRectification/P3FiniteNoiseEnergyDomination.lean
```

All four `#print axioms` results contain only `propext`, `Classical.choice`,
and `Quot.sound`. Initial elaboration identified that the measurable division
API is `AEStronglyMeasurable.div₀`, not `div_const`; this was repaired before
acceptance. There are no `sorry` declarations or added axioms.

Scope: fixed positive noise, local time control, scalar bounded-observable
derivative. The inverse-square noise factor is explicit, so this proves no
uniform zero-noise estimate. It does not instantiate a general evolving NSR-S
fibre or establish weak PDE/source identification, RLF, or global posterior
regularity. G3-1/G3-2 remain blocked.
