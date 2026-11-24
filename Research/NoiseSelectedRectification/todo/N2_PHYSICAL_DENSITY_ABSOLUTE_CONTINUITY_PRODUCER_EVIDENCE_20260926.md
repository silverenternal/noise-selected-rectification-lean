# N2 physical-density absolute-continuity producer (2026-09-26)

`N2PhysicalDensityAbsoluteContinuityProducer20260926.lean` registers two
kernel-checked producer lemmas:

- `withDensity_physical_absolutelyContinuous`: a physical measure of the form
  `μ.withDensity w` is absolutely continuous with respect to `μ`;
- `restricted_withDensity_physical_absolutelyContinuous`: the same statement
  for every restricted allocation cell.

The proofs invoke Mathlib's `withDensity_absolutelyContinuous` theorem and use
only the trusted boundary (`propext`, `Classical.choice`, `Quot.sound`). This
closes the absolute-continuity sub-interface whenever a caller supplies an
actual withDensity representation. It does not identify the NSR Hausdorff
measure with a density, and therefore leaves chart/image/coarea and
epsilon-dependent domination as explicit N2 transport obligations.

Validation: `lake build Research.NoiseSelectedRectification.N2PhysicalDensityAbsoluteContinuityProducer20260926` and trusted-boundary replay pass.
