# G2-2 affine base-footprint area-to-charge middleware — evidence

## Kernel-checked declarations

`G2_2AffineBaseFootprintAreaChargeMiddleware20260924.lean` proves that:

1. a pointwise `baseWeight ≤ c i` bound on the exact selected base footprint,
   together with its unweighted area comparison to the exact `(i,k)` affine
   cross-image, yields the required weighted integral comparison;
2. that result composes with the existing cross-indexed charge theorem to
   bound the same integral by the literal canonical `sliceCharge ... k`.

Focused verification:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineBaseFootprintAreaChargeMiddleware20260924.lean
```

passes.  Both printed axiom closures contain only `propext`,
`Classical.choice`, and `Quot.sound`.

After registration, the root-level target replay

```sh
lake build \
  Research.NoiseSelectedRectification.G2_2AffineBaseFootprintAreaChargeMiddleware20260924
```

also completed with exit 0 on 2026-09-24.

## Disposition

**Passed scoped middleware; producer blocked.**  The former opaque weighted
handoff is reduced to the explicit unweighted statement

```lean
volume footprint ≤ μH[1] (affineJointImage A hnonescape hne (i,k)).
```

Proving it requires a measured map from the selected derivative tangent
footprint to that same ambient cross-image, including same-child incidence.
Neither component is present in the current registered API.  Registration and
the focused target replay are complete; a later consolidated trusted-boundary
and coverage replay must include any additional middleware registered after
this record.
