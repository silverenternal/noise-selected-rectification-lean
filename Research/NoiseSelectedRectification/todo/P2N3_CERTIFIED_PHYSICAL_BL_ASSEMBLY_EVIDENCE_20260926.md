# Route-A certified physical BL assembly evidence (2026-09-26)

## Artifact

`P2N3CertifiedPhysicalBLAssembly20260926.lean` proves
`certified_physical_image_bounds_and_boundedLipschitzConvergence`.

## What is proved

For a countable family of target cell measures `ν i`, measurable embeddings
`f i`, a common constant `C`, and explicit certificates
`ν i ≤ C • Measure.map (f i) μ`, every measurable bounded nonnegative
observable has the quantitative image bound

```
∫⁻ y, observable test y ∂((ν i).restrict (f i '' s i))
  ≤ C * ∫⁻ x, observable test (f i x) ∂(μ.restrict (s i)).
```

The same theorem returns bounded-Lipschitz convergence of the law, provided
the caller supplies cellwise limits and one common finite-head tail estimate.
Thus the physical certificate and the final BL assembly are exposed as one
Route-A caller interface.

## Deliberate boundary

The theorem does not prove the certificate, identify `ν i` with Hausdorff or
coarea measure, construct NSR cells, or derive the common tail/cell limits.
Those remain explicit Route-A caller obligations and generic N6 gates.

## Verification

Focused command (from repository root):

```
lake env lean Research/NoiseSelectedRectification/P2N3CertifiedPhysicalBLAssembly20260926.lean
```

The module is imported by `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`; its only reported trusted axioms are the
project boundary (`propext`, `Classical.choice`, `Quot.sound`).
