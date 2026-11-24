# G2 normal-tube measurable-embedding audit

The explicit witness in `P2PositiveProductNormalChart` discharges the image
measurability obligation through a genuine homeomorphism:

* `positiveProductCoordinateHomeomorph` gives a homeomorph under continuous
  positive `scale`;
* image measurability is proved by
  `coordinate.symm.toMeasurableEquiv.measurableSet_image.mpr (hs.prod ht)`;
* injectivity for COV is obtained from
  `coordinate.injective.injOn`.

This pattern is unavailable for the general NSR-S fibre.  The generic
`P1GeneralFiniteNormalTube` interface assumes only `Set.InjOn chart domain`
and measurable rectangle domain.  Those hypotheses suffice for the ambient
square COV but do not imply that `chart '' domain` is measurable.  A
project-level normal-tube theorem therefore still needs either:

1. a homeomorphism/measurable embedding for each owned physical chart, or
2. an explicit measurable-image theorem (for example, a Borel injective
   continuous map on a Borel domain) together with its hypotheses discharged.

No such embedding or image-allocation theorem is exported by the current
NSR-S chart files; adding one would require constructing the physical
normal-bundle map and proving continuity/injectivity on owned cells.

## Build evidence

Command: `lake env lean Research/NoiseSelectedRectification/P2PositiveProductNormalChart.lean`

Exit status: 0.  The reported COV declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`; no user axiom or `sorryAx`
appears.

The inverse-cell theorem contains the exact API proof internally:
`coordinate.symm.toMeasurableEquiv.measurableSet_image.mpr (hs.prod ht)`.
This is not exported as a standalone lemma; extracting a wrapper would add
no new content and was deliberately avoided.  For general NSR-S charts the
corresponding `coordinate.symm`/`MeasurableEquiv` object is still absent.
