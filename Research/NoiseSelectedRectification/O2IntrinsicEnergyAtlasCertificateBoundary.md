# O2-2 intrinsic energy-atlas certificate

## What is now derived

`P1IntrinsicEnergyAtlasCertificate.lean` makes the existing countable-atlas
chain executable from one named geometry package rather than from a supplied
series bound or a declared complement mass.  The certificate contains:

- actual chart/derivative/residual data from the finite normal-tube module;
- a positive radius and verified normal chart window;
- chartwise normal scales, whose product is retained as the spectral tube
  factor;
- a spectral exponential estimate for the actual prior-weighted tangential
  chart volume, retaining the product of normal scales instead of replacing
  it with a minimum-scale proxy;
- measurable chart images; and
- a pointwise cover of the *literal* low-residual-energy sublevel set.

It has no `Summable` field and no field named `complementMass`.  The spectral
volume condition is transparently converted to the existing intrinsic budget
regime, which derives summability internally and hence the uniform
positive-noise tail of the real least-index allocated chart masses.  Overlap
is handled by a formally proved pairwise-disjoint allocation of the actual
chart images, not by assuming a multiplicity divisor.

The generic certificate does not call this product a derivative Gram factor.
`P1DerivativeLinkedEnergyAtlasCertificate.lean` separately identifies it
with the genuine `sqrt(det(DF DF†))` `J_perp` at each real chart basepoint.

Separately, the supplied energy cover implies a genuine energy barrier on the
literal chart-union complement.  `P1ActualEnergyAtlasReassembly` then proves
that this complement is super-polynomially negligible after any fixed normal
rescaling, uniformly in the finite head.  The certificate also exposes the
exact evidence identity: allocated chart series plus this real complement.

## Deliberate remaining boundary

The new theorem does not manufacture an instance of the certificate for an
arbitrary nonlinear `F : R^d → R^m`.  Such an application must still derive
the countable charts, normal radii, transverse slope bounds, prior-weighted
volume decay, measurable images, and low-energy cover from the Borel frame
and local product charts.  The certificate prevents those missing facts from
being smuggled in as `Summable` or a complement-mass assumption, but it cannot
replace their geometry.

It also does not prove nonlinear coarea/Hausdorff fibre disintegration,
compatible arbitrary-F chart construction, or a global normal injectivity
radius.  Those belong to the distinct normal-bundle/coarea layer.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1IntrinsicEnergyAtlasCertificate.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1IntrinsicEnergyAtlasCertificate.lean
```

The key derived tail and complement theorems print no `sorryAx` dependency.
