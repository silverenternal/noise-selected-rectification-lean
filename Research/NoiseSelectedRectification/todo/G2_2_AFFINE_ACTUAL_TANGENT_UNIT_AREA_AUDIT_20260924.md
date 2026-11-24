# G2-2 affine actual-tangent unit-area audit (2026-09-24)

## Passed atoms

`affineSheet_tangent_finrank_eq_one` proves that the exact kernel

```text
(fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward x) x).ker
```

has finrank one.  The proof uses the checked equality with the kernel of the
literal affine derivative, its surjective one-dimensional range, and
rank-nullity in the two-dimensional ambient plane.

`exists_local_affineActualZeroSlice_volume_eq_H1_of_unitJacobian` consumes the
existing `exists_owned_actualZeroSlice_area_formula`.  On its exact returned
ball, every Borel cell satisfying the literal unit actual-tangent Jacobian has

```text
volume cell = H¹ (actualZeroSlice ... x '' cell).
```

Mathlib's `InnerProductSpace.euclideanHausdorffMeasure_eq_volume` is applied
only to the one-dimensional derivative-kernel type.  Ambient `H¹` on the
plane is unchanged.

## Exact remaining blocker

The sole analytic atom still needed for unconditional affine instantiation is

```text
normalGramFactor (actualTangentMap ... x (p0.fst,t)) = 1
```

on the certified local ball.  No existing declaration proves this.  The
proved affine normal-Gram theorem concerns
`rankSelectedNormalRestriction affineSheetPlaneForward x`; it is not the
`fderiv localInverse ∘ euclideanProductInr` occurring here.

The current allocation also drops the returned radius, so a final producer
must retain both this unit tangent identity and containment of the exact
footprint in the same certified ball.

Status: dimension and local area transport `passed`; unit actual-tangent
Jacobian and retained-radius handoff `blocked`.
