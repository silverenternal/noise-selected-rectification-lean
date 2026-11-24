# N1 affine tangent-Gaussian physical intrinsic closure semantic audit (2026-09-24)

## Status

`passed_scoped`; registered.  Focused and full registered-tree replay passed,
and the transitive trusted boundary uses only `propext`, `Classical.choice`,
and `Quot.sound`.

## Literal alignment

- Each pair cell is the existing concrete natural owner at
  `Nat.pair p.1 p.2`.
- `Nat.pair` is surjective with witness `Nat.unpair`, so the union of the pair
  cells is exactly the existing natural-index union and hence exactly the
  registered full physical cylinder.
- Its base decodes by `Nat.unpair_pair` to the same literal pair `p`.
- Ordered disjointification is removed only with the proved identity for the
  already pairwise-disjoint encoded base family.
- The physical cell and density use the same `qPhysical`.
- Every local tangent integral and the global pointwise reassembly use
  `affineTangentGaussianEnvelope` on the same `affineJointImageTangentBase`.
- The actual-zero-slice lift, horizontal parametrization, pair base, and
  cross-image all retain the same `A`, `hnonescape`, `hne`, and `p`.

The physical weight is exactly

```text
affineExplicitRawDensity (z - (qPhysical : Plane)).
```

It is a translated raw density.  The module does not identify it pointwise
with the unshifted raw density, frozen seed, tangent Gaussian, or intrinsic
`G_q` density.  Only exact COV identifies its integral with the coupled
coordinate density on the corresponding coordinate cell.

The `actualZeroSlice`/horizontal-param equality requires
`t ∈ affineJointImageTangentBase ... p`.  Outside that base the auxiliary
lift is definitionally selected as zero and no zero-slice identity is
available or used.

## Analytic audit

The product bound uses the registered inequality

```text
affineCoupledDensity a t <= 1 * affineTangentGaussianEnvelope t.
```

The integral of the normal factor `1` on `Icc (-R) R` is bounded by
`affineUniformNormalDeterminantConstant R`.  The radius hypothesis `0 <= R`
matches the existing finite-window convention.

The tangent Gaussian is pointwise at most the pulled-back complete intrinsic
`G_q` density.  Pointwise weighted reassembly integrates this inequality on
each pair base and charges every globally disjoint cross-image once.

The exact union equality separately gives finite translated-raw mass of the
complete physical cylinder.  The final intrinsic theorem is an upper bound
between integrals; it does not identify the physical density with the
intrinsic density or assert finiteness of the intrinsic measure.

No coefficient family, coefficient floor, unweighted base-area comparison,
or canonical-child repeated charge occurs in the final theorem.

## Relation to the rate-1/4 route

`N1AffineWeightedPhysicalIntrinsicReassembly20260924` remains a valid
conditional middleware module for arbitrary supplied coefficients.  It is
not used as the final closure because its extra tangent-to-coefficient premise
is unnecessary after direct pointwise intrinsic-density domination.
