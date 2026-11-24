# N1 affine explicit second-coordinate Gaussian marginal blueprint (2026-09-24)

## Objective

Identify the second coordinate of the normalized second-stage explicit affine
law as the centred Gaussian of variance `1/2`, on arbitrary Borel events, and
then expose its first two moments through Mathlib's Gaussian-measure API.

## Literal objects

For `q : affineSheetPlaneStratum ()`, retain exactly

```text
affineExplicitProductChart q
affineExplicitNormalizedPhysicalMeasure q
affineNormalizedCoupledMeasure
affineCoupledDensity a t
volume
```

For a Borel set `S : Set ℝ`, the physical event is exactly

```text
affineExplicitProductChart q ⁻¹' (univ ×ˢ S).
```

No selected inverse, canonical restriction, live density, or old-manuscript
object is involved.

## Atomic proof chain

1. Reuse the checked fixed-second-coordinate identity

   ```text
   ∫⁻ a, affineCoupledDensity a t
     = sqrt(pi) * exp(-t²).
   ```

2. Apply symmetric set Tonelli on the literal event `univ ×ˢ S`.
3. Divide by the already checked normalizer `pi` and pull that constant into
   the one-dimensional restricted integral.
4. Prove pointwise that the resulting density is Mathlib's
   `gaussianPDF 0 (1/2)`.
5. Use the global normalized coordinate pushforward to transport the exact
   arbitrary-Borel formula back to the physical law.
6. Package the marginal as a pushforward-measure identity with
   `gaussianReal 0 (1/2)`.
7. Invoke the Gaussian moment API to obtain mean `0` and variance `1/2`.

## Mathematical content

The joint exponent is `(a+t)² + t²`. At fixed `t`, translation `a ↦ a+t`
leaves a factor `exp(-t²)`, and normalization by `pi` changes
`sqrt(pi) exp(-t²)` into `pi⁻¹/² exp(-t²)`, the density of `N(0, 1/2)`.
Together with the separately proved first marginal `N(0,1)`, this records two
diagonal entries of the exact covariance matrix. The off-diagonal covariance
`-1/2` remains a separate atom; it must not be inferred merely from the two
marginals.

## Failure gate

The result is accepted only if the arbitrary-set theorem uses the literal
preimage of `univ ×ˢ S` and the same normalized measure. A density-shaped
formula without a pushforward or arbitrary-Borel event identity is
insufficient. No conclusion about a live selected posterior is permitted.
