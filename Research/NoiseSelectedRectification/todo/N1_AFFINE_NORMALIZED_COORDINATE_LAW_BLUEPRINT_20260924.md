# N1 affine normalized coordinate-law blueprint (2026-09-24)

## Exact objects

- Physical law:
  `affineExplicitNormalizedPhysicalMeasure q`.
- Coordinate map: the identical global chart `affineExplicitProductChart q`.
- Coordinate reference: `(volume : Measure ℝ).prod volume`.
- Coordinate density:
  `affineCoupledDensity a t / ENNReal.ofReal Real.pi`.

No selected local inverse, frozen-Haar density, canonical child, or live
posterior is substituted into this node.

## Atomic target

1. Prove restricted COV for every measurable coordinate event `S`:

   ```text
   ∫⁻ z in chart q ⁻¹' S, physicalWeight q z ∂volume
     = ∫⁻ p in S, affineCoupledDensity p.1 p.2 ∂(volume.prod volume).
   ```

2. Define the normalized coupled coordinate measure and prove it has mass
   one using the already checked exact normalizer `π`.
3. Prove the exact pushforward identity

   ```text
   Measure.map (chart q) (normalizedPhysicalMeasure q)
     = normalizedCoupledCoordinateMeasure.
   ```

This makes centre-independence of the full normalized coordinate law literal,
rather than inferring it from full-mass calculations.

## Proof skeleton

- Pull the indicator of `chart q ⁻¹' S` through the measure-preserving global
  inverse.
- Use the chart right inverse pointwise; do not enlarge or alter `S`.
- Pull the constant `π⁻¹` through each restricted `lintegral`.
- Extensionalize the two measures on measurable events.

## Failure gate

If the event on either side is not the exact preimage of the same `S`, or if
the density is changed to the live selected density, the theorem is rejected.
This node proves no marginal formula, tail rate, or live-posterior identity.
