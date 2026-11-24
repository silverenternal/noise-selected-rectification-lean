# N1 same-cell Euclidean inverse measurability — blueprint (2026-09-24)

## Exact question

Does the strict Euclidean inverse chart have the restricted-measure strong
a.e. measurability needed to state later integrability questions on the very
same compact COV cell?

## Producer and target

`P2NSRSEuclideanInverseCOV.exists_compact_owned_euclideanLocalInverseCOVCell`
already selects a compact Borel `WithLp 2` closed ball and proves
`LipschitzOnWith K Xi C` for the literal strict inverse `Xi`.

The target is only
`AEStronglyMeasurable Xi (volume.restrict C)`, with precisely that witness
cell `C` and Euclidean volume on its `WithLp 2` coordinate type.

## Construction

Obtain the existing COV-cell witness unchanged.  Convert its Lipschitz-on
certificate to `ContinuousOn`, then use the Borelness of the same cell with
`ContinuousOn.aestronglyMeasurable`.

## Failure gate

Reject any result that changes the cell, replaces `Xi` by a raw-product chart,
or changes the restricted source measure.  Reject a claim of integrability,
normal rescaling, Jacobian comparison, Fubini, coarea, or `G_q` control.

## Replay

```text
lake env lean Research/NoiseSelectedRectification/P2N1EuclideanInverseMeasurability.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```
