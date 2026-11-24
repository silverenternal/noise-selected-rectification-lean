# G3-2 direct `L¹` centered-source interface evidence (2026-09-24)

## Atomic question

The registered DCT consumer
`P3NoiseUniformCenteredEnergySourceLimit20260921.tendsto_normalized_centeredEnergySource`
requires a common pointwise integrable majorant and an a.e. source limit.  The
finite-noise producer `P3FiniteNoiseEnergyDomination` instead yields an
inverse-square estimate, and
`P3InverseSquareEnvelopeObstruction20260918` plus
`P3TwoPointCenteredSourceObstruction20260918` show that this estimate and
bounded finite-support data do not produce that DCT majorant.

The earliest remaining analytic question is therefore whether the *actual*
`centeredEnergySource` can be proved to converge in `L¹`; a pointwise majorant
is sufficient for this, but is not logically required by the integration step.

## Checked artifact

`P3NoiseUniformL1CenteredEnergySourceLimit20260924.lean` proves:

```lean
P3NoiseUniformL1CenteredEnergySourceLimit20260924
  .tendsto_normalized_centeredEnergySource_of_L1
P3NoiseUniformL1CenteredEnergySourceLimit20260924
  .tendsto_deriv_energyPosteriorObservable_of_L1_source
```

For the concrete project definitions `centeredEnergySource` and
`energyPosteriorObservable`, the first declaration takes:

1. a.e. strong measurability of limiting source `f`;
2. eventual integrability of each concrete finite-noise centered source;
3. direct convergence of
   `∫⁻ x, ‖centeredEnergySource ε_n x - f x‖ₑ ∂μ` to zero;
4. convergence of the actual likelihood evidence to a nonzero `z`.

It returns convergence of the normalized source integral.  The second theorem
additionally transports an explicitly supplied finite-noise derivative
identity to its derivative limit.

This is a distinct consumer from the DCT theorem: it assumes **neither** a
common pointwise majorant **nor** pointwise a.e. convergence.  It does not
prove the new `L¹` premise, evidence convergence, a static G2 theorem,
compact-time uniformity, an identified distributional source, a PDE, or any
G4 conclusion.

## Earliest producer disposition

The immediately admissible producer task is now sharply stated: derive the
above direct `L¹` convergence for the literal NSR-S `centeredEnergySource`,
or give an NSR-S instance/refutation showing it fails.  The old inverse-square
bound cannot discharge it by itself; the two-point countermodel prevents
inferring it from finite support, bounded observable, nonnegative energy, and
bounded energy derivative alone.  Thus this entry is `in_progress` middleware,
while G3-2 remains `blocked` upstream.

## Validation

```sh
lake env lean Research/NoiseSelectedRectification/P3NoiseUniformL1CenteredEnergySourceLimit20260924.lean
lake build Research.NoiseSelectedRectification.P3NoiseUniformL1CenteredEnergySourceLimit20260924
```

The focused direct Lean check passes.  Both declarations print only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
The registered module build completed 2,656 jobs.  The sequential trusted
boundary replay checked 14,257 VPSP declarations and
`check_nsr_trusted_boundary.sh` passed.  Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g3_l1_source_interface.json` records
536 cited / 1,128 import-closure / 0 missing / 0 uncovered (SHA-256
`7ca1a417c562818080e68ccb397de2f25f8a654c51b35fc8270b6b0d9f125c1d`).
`git diff --check` passed.
