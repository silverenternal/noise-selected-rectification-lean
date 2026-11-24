# N1 affine weighted physical intrinsic reassembly blueprint (2026-09-24)

## Fixed literal objects

Fix one physical centre `qPhysical`, radius `R`, translated physical weight
`affineExplicitFibrewisePhysicalWeight qPhysical`, and pair `p`.

The only natural-index base is

```text
n |-> affineJointImageTangentBase A hnonescape hne (Nat.unpair n).
```

The physical pair cell is its `Nat.pair p.1 p.2` owner under the exact
fixed-centre physical chart.  Definitionally, its retained tangent owner is
the existing `pairDisjointifiedTangentBase ... p`.

## Analytic chain

1. Apply exact same-cell physical COV.
2. Apply the already proved separable Gaussian product envelope.
3. Enlarge only the normal integral from `Icc (-R) R` to the full real axis.
4. Keep the tangent Gaussian integral on the exact pair-owned base.
5. Under the pointwise premise `tangentGaussian t <= c p.1` on that base,
   integrate to `c p.1 * H1(affineJointImage ... p)`.
6. Use pairwise disjointness and literal one-time intrinsic reassembly.

The full-axis normal integral is a common finite constant independent of
`qPhysical`, `R`, and `p`.

## Direction boundary

The intrinsic floor premise is

```text
c i <= intrinsicDensity z.
```

The weighted tangent premise is

```text
tangentGaussian t <= c i.
```

They are separate hypotheses with different directions.  The first does not
imply the second, so the final theorem exposes the second as its only new
analytic premise.
