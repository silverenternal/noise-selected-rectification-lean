# N1 affine normalized physical-cylinder exhaustion blueprint (2026-09-24)

## Atomic objective

Fix one literal affine centre `q`.  For the probability measure already
defined by

```text
P_q = volume.withDensity
  (fun z => affineExplicitFibrewisePhysicalWeight q z /
    affineExplicitPhysicalNormalizer q),
```

prove for the literal cylinder

```text
C_q(R) = affineExplicitProductChart q ⁻¹'
  (Icc (-R) R ×ˢ univ)
```

that `P_q(C_q(R)) -> 1` and `P_q(C_q(R)ᶜ) -> 0` as `R -> +∞`.

## Predecessor edges

1. `N1AffineExplicitPhysicalNormalizer20260924` supplies the exact identity
   `affineExplicitPhysicalNormalizer q = ENNReal.ofReal Real.pi`, the literal
   normalized density and measure, and their probability certificate.
2. `N1AffineFixedCentreFullCylinderExhaustion20260924` supplies the same
   centre, chart, physical weight, ambient volume, cylinder, inside-mass
   convergence, and complementary raw-tail convergence.

## Typed proof atoms

1. For every measurable physical set `S`, expand `withDensity_apply` and
   factor the fixed denominator from the restricted `lintegral`:

   ```text
   P_q(S) = (∫⁻ z in S, affineExplicitFibrewisePhysicalWeight q z ∂volume)
     / ENNReal.ofReal Real.pi.
   ```

   This is the sole middleware needed between the two predecessor modules.
2. Specialize this identity to `C_q(R)` and compose the registered raw
   inside-mass limit with multiplication by the fixed inverse of `π`.
3. Rewrite the full raw mass as the normalizer and then as
   `ENNReal.ofReal π`.  Positivity and finiteness of `π` reduce the normalized
   limit exactly to `1`.
4. Specialize the same identity to `C_q(R)ᶜ`; the registered raw complementary
   tail tends to zero, and multiplication by the fixed inverse preserves this
   limit.

## Literal-object audit gate

The centre is the identical `q`; the map is the identical
`affineExplicitProductChart q`; the density numerator is the identical
`affineExplicitFibrewisePhysicalWeight q`; the base measure is ambient
`volume`; and the set is the identical closed normal cylinder.  No selected
cell, canonical region, frozen-Haar factor, local inverse determinant, or live
selected posterior may be substituted.

## Failure and retirement condition

If the normalized measure cannot be expanded on the same measurable cylinder,
record the precise `withDensity`/restriction type mismatch and stop.  Do not
identify the explicit normalized law with the live selected inverse-COV law.

## Scope

This node proves qualitative tightness of the explicit translated-raw affine
probability law in its normal chart coordinate.  It gives no quantitative tail
rate, no uniformity in `q`, and no identification with the generic NSR-S
posterior.
