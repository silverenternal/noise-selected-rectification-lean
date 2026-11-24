# G2-2 affine C1 determinant Gaussian normal-tube blueprint (2026-09-24)

## Exact target

For one literal
`Q : AffineC1AlignedFirstNormalTubeCell q hnonescape`, compose on `Q.P`:

1. `Q.inverseCOV_window`;
2. the direct cylinder on `alignedNormalWindow Q.P`;
3. the live-density determinant product envelope;
4. the finite integral of its constant normal factor on that same projected
   window;
5. the exact bound of its retained tangent factor by `Q.P.R.c 0`; and
6. the generic aligned Gaussian normal-tube theorem.

The conclusion bounds the literal physical Gaussian mass on `Q.P.cell` by

```text
((affineAlignedLiveEnvelopeConstant Q.P prior H
    * (alignedEnvelopeBaseScale Q.P)⁻¹)
  * alignedNormalIntegralConstant Q.P)
  * sliceCharge ... 0.
```

## Remaining hypotheses

The direct theorem keeps only:

* `0 < epsilon`;
* `H ≠ ⊤` and the pointwise bound for
  `affineAlignedLiveInverseDeterminant Q.P` at the exact preimages occurring
  in `frozenHaarPulledProductDensity`;
* physical and coordinate integrability;
* coordinate-cell measurability; and
* measurability of the literal live frozen-Haar product density.

There is no `affineCoupledDensity` premise or occurrence.

## Atomic proof skeleton

1. Destructure `Q.inverseCOV_window` without changing `Q.P`.
2. Invoke
   `affineAligned_liveDensity_productEnvelope_of_determinantBound` with the
   supplied `H` and exact determinant bound.
3. Obtain measurability of both factors from
   `affineAligned_liveEnvelope_measurable`.
4. Use `measurableSet_alignedNormalWindow` and the direct
   `Q.P.cylindricalNormalDomain` producer.
5. Use
   `lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le` for the
   displayed finite normal constant.
6. Use `affineAlignedBaseWeight_le_retainedCoeff Q.P` for the same `(0,0)`
   charge coefficient.
7. Apply the generic aligned Gaussian normal-tube theorem literally.
8. Record finiteness of the displayed normal constant from `H ≠ ⊤` as a
   separate theorem, without claiming the `sliceCharge` itself is finite.

## Failure gate

Dropping the determinant bound leaves the selected local-inverse Jacobian
uncontrolled.  C1 regularity at points does not by itself export one common
numeric determinant bound on the product domain.  Dropping positive epsilon
removes the currently used likelihood bound theorem.  Neither gap may be
filled by replacing the live density with a raw/global seed or with
`affineCoupledDensity`.

## Scope

This is a direct finite-cell normal-tube bound.  It proves no uniform bound in
epsilon or across cells, no tail summation, posterior limit, coarea theorem,
novelty, or priority claim.
