# N1 affine explicit first-coordinate Gaussian marginal blueprint (2026-09-24)

## Objective

Determine the exact first-coordinate marginal of the already normalized
second-stage explicit affine physical law.  The coordinate, centre, density,
and volume must remain those of the registered fixed-centre product chart.

## Literal objects

For `q : affineSheetPlaneStratum ()`, use only

```text
affineExplicitProductChart q
affineExplicitFibrewisePhysicalWeight q
affineExplicitNormalizedPhysicalMeasure q
volume
```

For a Borel set `S : Set ℝ`, the physical event is exactly

```text
affineExplicitProductChart q ⁻¹' (S ×ˢ univ).
```

No canonical-region restriction, selected local inverse, frozen-Haar factor,
or live selected density may be inserted.

## Atomic proof chain

1. Complete the square in the literal coordinate density:

   ```text
   a² + 2*a*t + 2*t² = a²/2 + 2*(t+a/2)².
   ```

2. Use translation invariance in `t` and Mathlib's Gaussian integral to prove

   ```text
   ∫⁻ t, affineCoupledDensity a t
     = exp(-a²/2) * sqrt(pi/2).
   ```

3. Transport the indicator of the exact physical preimage through
   `measurePreserving_affineExplicitProductChartInv q`.
4. Apply set-valued Tonelli on `S ×ˢ univ` and insert the fixed-`a` integral.
5. Divide by the already proved whole-plane normalizer `pi` and pull the
   constant into the one-dimensional restricted integral.
6. Prove the coefficient identity

   ```text
   sqrt(pi/2) / pi = 1 / sqrt(2*pi),
   ```

   exposing the conventional standard-normal density.
7. Specialize `S = Icc (-R) R` to upgrade the earlier cylinder exhaustion to
   an exact finite-radius probability formula.

## Expected theorem

For every Borel `S`,

```text
P_q {z | (affineExplicitProductChart q z).1 ∈ S}
  = ∫⁻ a in S, (2*pi)^(-1/2) * exp(-a²/2) ∂volume.
```

This is pointwise in `q`, although the resulting marginal is independent of
`q` because the chart has already absorbed the physical translation.

## Semantic boundary

The result is a marginal theorem for the explicit translated-raw probability
law only.  It does not identify that law, its marginal, or its cylinders with
the live selected inverse-COV posterior.
