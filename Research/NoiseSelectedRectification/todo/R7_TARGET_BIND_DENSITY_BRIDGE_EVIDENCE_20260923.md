# R7-COV-2 target-bind density bridge — evidence (2026-09-23)

## Scope

`R7TargetBindDensityBridge20260923.lean` is a finite-Borel-window (`J`) atom.
It identifies the exact target normal-coordinate bind with a joint density
against `volume.prod volume`, then records the pointwise dependence of that
density on the base coordinate through `x^2`.

## Certified statements

For `hJ : MeasurableSet J`, the module proves:

```lean
r7BaseMeasure.bind
  (fun x => Measure.map (Prod.mk x) (r7LiteralTarget L beta J x)) =
  (volume.prod volume).withDensity (r7TargetJointDensity L beta J)
```

where

```lean
r7TargetJointDensity L beta J (x, u) =
  ENNReal.ofReal (scalarStandardGaussianDensity x) *
    r7TargetDensity L beta J x u
```

and the exact pointwise factorization

```lean
r7TargetJointDensity L beta J (x, u) =
  r7TargetJointSquareDensity L beta J (x ^ 2) u.
```

The proof uses the existing measurable target kernel, `Measure.compProd_withDensity`,
`Measure.compProd_const`, `prod_withDensity_left`, and `withDensity_mul`.

## Explicit boundary

This is not a jointly-`u` tagged-square transport theorem.  It neither maps
`(x,u)` to `(x^2, sign x, u)`, reassembles sign branches, proves a positive
normalizer, defines a normalized posterior, nor establishes an exhaustion or
TV statement.  Those obligations remain R7-COV-3 through R7-COV-5.

## Focused replay

Run from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7TargetBindDensityBridge20260923.lean
```

Observed result on 2026-09-23: exit code 0.  The two printed theorem audits
report only standard logical axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorryAx`.

The module is registered in `lakefile.lean` and the trusted-boundary manifest.
Full replay passed at 9,679 jobs; `NSRTrustedBoundary` checked 13,427 VPSP
declarations, with 531 cited / 1,029 local / 0 missing / 0 uncovered.
Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_target_bind_density.json`
has SHA-256 `07be4470fd09956bd44c0dd2b87fa702769cf6dcc1df42b47f5734fba064d05f`.
