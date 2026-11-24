# G2-2 affine C1 determinant Gaussian normal-tube audit (2026-09-24)

## Literal-object closure

| Interface | Exact object in the consumer | Status |
|---|---|---|
| physical cell | `Q.P.cell` | unchanged |
| allocation and centre | `Q.P.R.A`, label `0` | unchanged |
| inverse-COV window | radius ball exported by `Q.inverseCOV_window` | same selected chart and centre |
| derivative equivalence | `affineAlignedSelectedDerivativeEquiv Q.P` | definitionally the equivalence in the live density and frozen pullback |
| source density | `affineAlignedLiveInverseCOVDensity Q.P prior epsilon` | unchanged |
| determinant point | `e.symm (WithLp.toLp 2 p)` | exact frozen-Haar preimage |
| cylinder window | `alignedNormalWindow Q.P` | exact projected window |
| cylinder | `Q.P.cylindricalNormalDomain` | direct proved producer |
| tangent footprint | `canonicalOwnedBaseFootprint ... Q.P.cell` | exact same-cell footprint |
| tangent coefficient | `alignedEnvelopeBaseScale Q.P` | bounded by exact `Q.P.R.c 0` |
| charge | canonical `sliceCharge ... 0` | same label and allocation |

No equality is inferred from similarly shaped coordinates or densities.

## Density boundary

The theorem uses the determinant envelope for the literal live density.  A
search of the module has no `affineCoupledDensity` occurrence.  In particular,
it does not route through the synthetic raw/global coupled model.

The remaining pointwise premise is exactly

```lean
affineAlignedLiveInverseDeterminant Q.P
  ((affineAlignedSelectedDerivativeEquiv Q.P).symm
    (WithLp.toLp 2 p)) ≤ H
```

for `p` in the same projected-normal-window by canonical-base-footprint
product consumed downstream.

## Finiteness boundary

`H ≠ ⊤` proves that the displayed normal constant is finite.  The theorem
does not infer finiteness of `sliceCharge`, nor any uniformity in `epsilon`,
cell labels, or allocations.

## Non-claims

This is one finite-cell upper bound.  It proves no unconditional determinant
bound, raw/live equality, global tail sum, posterior limit, generic coarea
theorem, priority, novelty, journal tier, or submission readiness.

