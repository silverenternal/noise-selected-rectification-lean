# G2-2 affine selected-square area-ball shrink evidence (2026-09-24)

Artifact:

* `G2_2AffineSelectedSquareAreaBallShrink20260924.lean`

Main declarations:

* `affineCoordinateSquare_mono`
* `affineSquareAmbientPullback_mono`
* `exists_shrunk_selectedSquare_criterion_chartImage_subset_areaBall`
* `AffineSelectedSquareCommonCertifiedWindow`
* `exists_affineSelectedSquareCommonCertifiedWindow`
* `AffineSelectedSquareCommonCertifiedWindow.footprint_measurable`
* `AffineSelectedSquareCommonCertifiedWindow.footprint_subset_areaBall`
* `AffineSelectedSquareCommonCertifiedWindow.toSameCrossImageAreaCertificate`

Focused replay:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineSelectedSquareAreaBallShrink20260924.lean
```

Result: passed.  All printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

No registry or global ledger was edited.
