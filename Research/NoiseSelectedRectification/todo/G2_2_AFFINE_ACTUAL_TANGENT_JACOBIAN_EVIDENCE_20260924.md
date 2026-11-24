# G2-2 affine actual-tangent Jacobian evidence (2026-09-24)

Artifact:

* `G2_2AffineActualTangentJacobian20260924.lean`

Main declarations:

* `fderiv_affineSheet_derivativeRangeResidual_eq_base`
* `fderiv_affineSheet_euclideanCoordinate_apply_tangent`
* `affineSheet_actualTangentMap_eq_subtypeL_of_leftInverse`
* `affineSheet_actualTangentMap_normalGram_eq_one_of_leftInverse`
* `exists_affineSheet_actualTangent_normalGram_eq_one_on_closedBall`
* `exists_local_affineActualZeroSlice_volume_eq_H1`

Focused replay:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineActualTangentJacobian20260924.lean
```

Result: passed.  Every printed axiom set contains only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx` or custom axiom.

Scope: this closes the affine unit actual-tangent Jacobian and local area
producer.  It does not by itself prove containment of a later allocation
footprint in the returned ball and does not promote the generic NSR-S area
theorem.

No lakefile, trusted-boundary registry, or global ledger was edited by this
task.
