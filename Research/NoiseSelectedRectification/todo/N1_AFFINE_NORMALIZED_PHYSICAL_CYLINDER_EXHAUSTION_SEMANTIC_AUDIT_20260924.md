# N1 affine normalized physical-cylinder exhaustion semantic audit (2026-09-24)

## Literal identity table

| Role | Object used | Checked against predecessor |
|---|---|---|
| centre | `q : affineSheetPlaneStratum ()` | identical argument in both predecessor modules |
| physical map | `affineExplicitProductChart q` | identical chart in the cylinder definition and raw exhaustion |
| cylinder | `affineFixedCentreFullCylinder q R` | definitionally the preimage of `Icc (-R) R ×ˢ univ` |
| numerator | `affineExplicitFibrewisePhysicalWeight q` | identical translated-raw physical weight |
| base measure | ambient `volume` on `NSRSAmbient 2` | identical measure under `withDensity` and restricted `lintegral` |
| normalizer | `affineExplicitPhysicalNormalizer q` | exact same whole-plane integral; proved equal to `ENNReal.ofReal π` |
| probability law | `affineExplicitNormalizedPhysicalMeasure q` | identical `volume.withDensity` object from the normalizer module |

## Middleware audit

The theorem

```text
affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi
```

uses only `withDensity_apply`, measurability of the event and numerator,
constant extraction from a restricted `lintegral`, and the already proved
normalizer identity.  It introduces no replacement density or measure.

The inside and complement limit theorems then scale the two literal raw-mass
limits from the exhaustion module by the same finite constant `(ofReal π)⁻¹`.
The inside limit becomes exactly one by `inv_mul_cancel`; the complementary
limit remains zero.

## Semantic boundary

The result concerns the explicit translated-raw affine probability law only.
It does not identify that law with a live selected inverse-COV posterior.  In
particular it does not insert a selected local-inverse determinant, a
frozen-Haar factor, a canonical-region indicator, or an aligned physical
numerator.  The theorem is qualitative, pointwise in the fixed centre `q`, and
contains neither a uniform-in-centre estimate nor an explicit tail rate.

