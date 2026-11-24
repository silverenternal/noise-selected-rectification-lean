# N1 affine core-to-child subset evidence (2026-09-26)

`N1AffineCoreChildSubset20260926.lean` exposes two set-theoretic interfaces:

* `affineCanonicalRelativeInteriorCore_subset_affineCanonicalChild` sends every
  safe-core point to its literal canonical child using the checked
  core/boundary decomposition;
* `affineAnchoredCanonicalCoreCrossImage_subset_affineAnchoredCanonicalCrossImage`
  lifts that inclusion to the old-row/new-child cross-image.

No coverage, boundary-null, COV, or physical image claim is made.  The module
is registered as a lake root and its focused replay is:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCoreChildSubset20260926.lean
```

The replay succeeds; the declarations report only the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.
