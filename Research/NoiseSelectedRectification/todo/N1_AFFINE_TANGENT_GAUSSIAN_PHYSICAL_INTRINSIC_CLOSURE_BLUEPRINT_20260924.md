# N1 affine tangent-Gaussian physical intrinsic closure blueprint (2026-09-24)

## Final route

Retain the rate-`1/4` separable Gaussian result as conditional middleware.
For the final intrinsic closure use the sharper one-sided estimate

```text
affineCoupledDensity a t <= affineTangentGaussianEnvelope t
```

where `affineTangentGaussianEnvelope t = exp (-t^2)`.

On the fixed normal window the missing normal factor is exactly `1`, whose
integral is bounded by the already registered finite constant
`affineUniformNormalDeterminantConstant R` when `0 <= R`.

## Literal objects

Fix `qPhysical`, `R`, `A`, `hnonescape`, and `hne`.  For a pair `p`, use the
existing concrete natural-index physical cell at `Nat.pair p.1 p.2`:

```text
affineConcreteFibrewisePhysicalCell
  qPhysical R A hnonescape hne (Nat.pair p.1 p.2).
```

Its encoded base unfolds through `Nat.unpair (Nat.pair p.1 p.2)` to the
literal `affineJointImageTangentBase ... p`.  Since the encoded family is
already pairwise disjoint, ordered disjointification changes no base.

The pair family is a surjective reindexing of the natural family: the forward
map is `p ↦ Nat.pair p.1 p.2`, and the reverse witness is `Nat.unpair n`.
Therefore its union is exactly the already proved full cylinder

```text
affineExplicitProductChart qPhysical ⁻¹'
  (affineUniformNormalWindow R ×ˢ univ).
```

This exact equality also transports the existing finite-mass theorem to the
pair-indexed union without a new analytic hypothesis.

## Proof chain

1. Apply exact fixed-centre physical COV on the displayed concrete cell.
2. Apply product-section domination with normal envelope `1` and tangent
   envelope `affineTangentGaussianEnvelope`.
3. Bound the normal-window integral by
   `affineUniformNormalDeterminantConstant R`.
4. Rewrite the disjointified encoded tangent owner to the exact pair base.
5. Sum the local estimates over the pair-index physical family using its
   Borelness and pairwise disjointness.
6. Pull the common finite normal constant outside the `tsum`.
7. Apply `tsum_lintegral_tangentWeight_le_intrinsicMeasure_zeroFibre`, with
   pointwise domination supplied by
   `affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight` and
   the exact actual-zero-slice/horizontal-param identity.

The final theorem has no coefficient family and no extra pointwise premise.
Its only radius hypothesis is `0 <= R`.

The actual-zero-slice identity is used only under membership in the same
`affineJointImageTangentBase ... p`.  The chosen lift is defined as zero
outside that base, and no global identity is claimed there.
