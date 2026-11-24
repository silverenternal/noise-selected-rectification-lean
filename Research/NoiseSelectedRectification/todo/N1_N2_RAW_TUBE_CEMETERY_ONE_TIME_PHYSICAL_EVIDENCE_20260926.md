# N1 raw cemetery: one-time physical image allocation (2026-09-26)

`N1N2RawTubeCemeteryOneTimePhysical20260926.lean` keeps the actual raw cemetery images of `N1N2RawTubeCemeteryEnergyGate20260926` and disjointifies them by least natural chart index using the existing `P2NSRSCountableOwnershipCover.disjointifyCover`. The resulting `firstPhysicalCell` is contained in its original physical chart image, the shares are pairwise disjoint, and their countable union is exactly `allRawCemeteryPhysicalPoints`.

Under measurability of each literal image, `physicalUnion_likelihood_le_one_exponential` bounds the Gaussian mass of the **single union** by the existing promoted-gap tail. `tsum_firstPhysicalCell_likelihood_le_one_exponential` applies `integral_iUnion` to the disjoint shares, so their countable physical masses sum exactly to the union mass and obey the same one-gap tail. The image-measurability input is supplied chart by chart by `N1N2RawTubeCemeteryPhysicalCOV20260926.cemetery_physical_measurable_and_gaussianCOV` once its positive-noise, continuous-on-raw-domain, IFT-target, local-inverse agreement, and C1 premises hold.

`firstPhysicalCell_normalized_le_finiteNoiseCellMass` transports an original-image bound to the corresponding one-time physical share by nonnegative set-integral monotonicity. Its `hbudget` is precisely the conclusion of `N1N2RawTubeCemeteryFiniteNoiseMass20260926.ofReal_physicalCemeteryNormalized_le_finiteNoiseCellMass`, which still requires dimension, restricted-density integrability/measurability, and local COV premises. This gives a named local N1 budget for every one-time physical share without charging a point twice.

The common exponential bound applies to the unnormalized physical likelihood mass. The normalized N1 cell bounds have chart-dependent normal rank and do **not** imply that the sum of full raw cemetery charges is bounded by one gap integral. Original physical images may overlap; summing their individual COV identities would count intersections repeatedly. A global normalized raw budget still needs uniform rank/normalization or a compatible restricted-source COV for each allocated physical share, plus summability of the named full-cell budgets if that is the desired target.

Focused check from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1N2RawTubeCemeteryOneTimePhysical20260926.lean
```

Passed. Printed theorem audits list only `propext`, `Classical.choice`, and `Quot.sound`.
