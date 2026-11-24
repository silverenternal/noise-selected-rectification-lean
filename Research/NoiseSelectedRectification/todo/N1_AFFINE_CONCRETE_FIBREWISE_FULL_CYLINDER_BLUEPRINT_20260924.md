# N1 affine concrete fibrewise full-cylinder blueprint (2026-09-24)

## Target

Encode the concrete pair bases from
`N1AffineJointImageTangentBaseProducer20260924` into the natural-indexed API
of `N1AffineExplicitFibrewiseLocalMass20260924`, then prove:

1. Borel and pairwise-disjoint physical cells;
2. exact union equal to the fixed normal-window/full tangent-axis cylinder;
3. coefficient-one same-cross-image local mass bounds;
4. finite mass of the complete noncompact-tangent cylinder.

## Encoding

Define

```text
base n = affineJointImageTangentBase A hnonescape hne (Nat.unpair n)
image n = affineJointImage A hnonescape hne (Nat.unpair n).
```

The same decoded pair occurs in the base, area identity, local cell, and
right-hand cross-image.

## Local route

The encoded bases remain pairwise disjoint and cover `Set.univ : Set ℝ`.
Prove natural ordered disjointification is the identity, hence

```text
volume (disjointifyCover base n) = H¹(image n).
```

Feed this equality into the existing explicit local-mass theorem with
coefficient exactly one.

## Global finite-mass route

The cell union is the exact pullback of
`Icc (-R) R ×ˢ Set.univ`.  On this cylinder use

```text
affineCoupledDensity a t ≤ ENNReal.ofReal (exp (-(t^2))).
```

The normal interval has finite volume and the tangent Gaussian is integrable.
Prove an exact physical/coordinate COV for the full cylinder, then transport
coordinate finiteness back to the physical union.  Do not use total horizontal
`H¹`, which is infinite.

