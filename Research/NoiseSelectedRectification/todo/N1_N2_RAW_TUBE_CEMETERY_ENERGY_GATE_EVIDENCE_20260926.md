# N1 raw-tube cemetery: one physical Gaussian gap

`N1N2RawTubeCemeteryEnergyGate20260926.lean` applies the existing N2 near-level complement barrier to the actual N1 raw normal-coordinate map. Its F-side inputs are `HasCleanStratumCompatibility`, `HasLocalStratumOwnership`, `HasCanonicalNearLevelNonescape`, a nonempty zero fibre, and the existing `CertifiedRadiusAnchoredSliceAllocation`. The pointwise theorems use no new radius, coverage, prior, or COV hypothesis.

`rawTubeCemetery_physicalImage_subset_gap` and `allRawCemeteryPhysicalPoints_subset_gap` place every N1 cemetery image, including the union over all N1 indices, inside the **one** N2 promoted physical complement. `rawTubeCemetery_residualEnergy_ge_level_sq` proves that each actual inverse point has energy at least `(Classical.choose hnonescape)^2`. For positive `epsilon`, `rawTubeCemetery_likelihood_le_gap_exponential` bounds its genuine residual likelihood by `exp (-(level^2 / (2 * epsilon^2)))`.

The physical N2 complement is Borel and already has a single integrated Gaussian gap under a probability prior. `physical_gap_likelihood_le_one_exponential` records that existing estimate without summing a gap separately over N1 cells. This **does not** bound the N1 raw-coordinate cemetery integrals: their measure is normal Lebesgue × tangent Hausdorff with a live Jacobian multiplier, while the gap integral uses the ambient probability prior. A measurable common inverse-chart domain and an exact raw-to-physical COV identity are still needed before substituting one integral for the other. No measurability of the countable union of raw cemetery images is asserted.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryEnergyGate20260926.lean
```

The command exited 0. Every printed theorem has only `propext`, `Classical.choice`, and `Quot.sound` axioms. No full build or shared registry/ledger change was made for this file.
