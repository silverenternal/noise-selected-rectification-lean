# Evidence: G2-1 normal-tube/product COV blocker

Audited files:

* `Research/NoiseSelectedRectification/P1FiniteNormalTube.lean`
* `Research/NoiseSelectedRectification/P1GeneralFiniteNormalTube.lean`
* `Research/NoiseSelectedRectification/P1FiniteDimensionalTubeJacobian.lean`
* `Research/NoiseSelectedRectification/P2NSRSEuclideanProductCoordinate.lean`
* `Research/NoiseSelectedRectification/P2ProductRectangleLintegral.lean`
* `Research/NoiseSelectedRectification/P2PositiveProductNormalChart.lean`

The P1 theorems require `chart`, `derivative`, `Set.InjOn`, and pointwise
determinant bounds as hypotheses; they do not construct the NSR-S physical
normal-tube chart.  The P2 files prove product volume/Fubini and `WithLp`
transport identities, while `P2PositiveProductNormalChart` closes the
explicit positive-product witness and its normal-Gram COV.  `rg -n
'tube|normal|prod|integral|Jacobian|COV'` was used to inspect all
declarations; no theorem discharging the four missing project-level geometric
obligations in the blueprint was found.

This is a genuine blocker, not a failed Lean proof attempt: no additional
wrapper theorem was added because it would merely restate existing product
integral results without supplying the physical map or Gram Jacobian.
