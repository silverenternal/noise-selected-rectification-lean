# G3 stationary NSR-S centered-source gate — evidence (2026-09-24)

## Checked module

`P3NSRSStationaryCenteredSourceGate20260924.lean` imports the literal
`residualEnergy` and the existing direct `L¹` source interface. It defines
only a constant-in-time embedding and proves:

- `centeredEnergySource_stationary_eq_zero`;
- `integrable_centeredEnergySource_stationary`;
- `tendsto_lintegral_norm_centeredEnergySource_stationary`;
- `nsrs_residual_centeredEnergySource_stationary_eq_zero`.

Thus, for `E(t,x)=residualEnergy data x` and `E'=0`, the literal NSR-S
centered source is exactly zero and its `L¹` error to the zero source is zero
for every noise parameter and hence tends to zero along every filter.

## Interface audit

This does **not** prove the requested nontrivial NSR-S small-noise producer.
`NSRSFibreSkeleton` and the existing posterior interfaces expose a static
`residualEnergy data` and scale `ε`, but no time-indexed energy, temporal
derivative, or temporal differentiability certificate. Consequently no
nonstationary `centeredEnergySource`, named candidate source, or `L¹` error
can be instantiated from the present literal NSR-S data.

The stationary calibration does not establish evidence convergence, a
normalized derivative limit, a weak PDE, or G4. G3-2 remains `blocked`.
Re-entry requires a genuine NSR-S temporal energy/derivative interface plus
a concrete nonstationary `L¹` estimate (or an NSR-S-specific counterexample).

## Validation

```sh
lake env lean Research/NoiseSelectedRectification/P3NSRSStationaryCenteredSourceGate20260924.lean
lake build Research.NoiseSelectedRectification.P3NSRSStationaryCenteredSourceGate20260924
```

The focused Lean check passes. The exported declarations report only
`propext`, `Classical.choice`, and `Quot.sound`.
