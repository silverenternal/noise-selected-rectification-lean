# N1 live Gaussian slice-integrability transport evidence (2026-09-24)

Artifact: `N1NormalIntegrabilityTransport20260924.lean`.

`exists_owned_actualLiveSliceWeight_integrableOn` proves that an actual
owned NSR-S zero slice has a positive radius such that for each Borel tangent
subcell inside its closed ball and each **continuous** ambient observable
`psi`, the literal live weight

\[
  z\longmapsto
  \frac{c\,\exp(-\lVert z\rVert^2/2)\,\psi(z)}{\operatorname{normalGram}(z)}
\]

is `IntegrableOn` the actual slice image for its intrinsic Euclidean
Hausdorff measure.  The constant `c` is the actual
`GaussianPriorCompatibility.normalizingConstant` and the denominator remains
live at `z`.

The proof intersects the derived area, slice-agreement, and fixed-rank
reciprocal-Gram continuity radii.  It proves integrability after pulling the
weight back to the compact tangent closed ball, where the actual metric area
Jacobian multiplies a continuous function, then uses the checked Bochner
fixed-slice area equivalence to transport that fact to the image.  It does
not treat ambient Hausdorff measure as locally finite.

Focused validation:

```sh
lake env lean Research/NoiseSelectedRectification/N1NormalIntegrabilityTransport20260924.lean \
  -o /tmp/N1NormalIntegrabilityTransport20260924.olean
lake build Research.NoiseSelectedRectification.N1NormalIntegrabilityTransport20260924
```

Both passed.  The exported theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`.

Boundary: a merely measurable real observable is deliberately excluded:
compact support does not imply its integrability.  This is a local
fixed-slice finiteness/transport result only; it proves no normal tube,
coarea, canonical allocation or `sliceCharge` transport, countable assembly,
or posterior claim.
