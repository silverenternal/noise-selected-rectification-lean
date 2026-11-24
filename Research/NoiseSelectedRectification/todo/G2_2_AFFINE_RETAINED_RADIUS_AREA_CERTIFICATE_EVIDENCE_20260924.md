# G2-2 affine retained-radius area certificate evidence (2026-09-24)

Artifact:

* `G2_2AffineRetainedRadiusAreaCertificate20260924.lean`

Checked declarations:

* `exists_affineAnchoredCertifiedAreaWindow`
* `affineBaseFootprint_subset_certifiedTangentBall_of_chartImage`
* `AffineAnchoredCertifiedAreaWindow.footprint_subcell_area`
* `AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate`
* `AffineAnchoredCertifiedAreaWindow.toSameCrossImageAreaCertificate_of_chartImage`

Focused replay:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineRetainedRadiusAreaCertificate20260924.lean
```

Result: passed.  Every printed axiom set contains only `propext`,
`Classical.choice`, and `Quot.sound`.

Scope: the radius can now be retained at every anchored centre, exact
coordinate-image containment implies exact footprint containment, and the
existing same-cross-image certificate is instantiated once its literal
measurability and same-child premises are present.  The current allocation
does not itself provide the coordinate-image containment, so no unconditional
global allocation claim is made.

No lakefile, trusted-boundary registry, or global ledger was edited.
