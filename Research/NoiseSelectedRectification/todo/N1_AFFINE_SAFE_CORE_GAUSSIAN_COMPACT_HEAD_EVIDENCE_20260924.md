# N1/G2 affine safe-core Gaussian compact-head evidence (2026-09-24)

## Lean artifact

`Research/NoiseSelectedRectification/N1AffineSafeCoreGaussianCompactHead20260924.lean`

The file closes the measure/topology bridge requested for the second-stage
affine specialization:

1. `affineTangentStandardGaussian` is the pushforward of `gaussianReal 0 1`
   through the proved horizontal isometry.
2. `affineTangentStandardGaussian_absolutelyContinuous_H1_restrict` proves
   that this law is absolutely continuous with respect to ambient `H¹`
   restricted to the literal affine zero fibre.
3. `affineTangentStandardGaussian_candidateUnion_compl` combines that
   transport with the proved `H¹`-a.e. safe-core cross-image cover and the
   proved inclusion of those cross-images in the literal refined candidate
   union.  The candidate complement has zero tangent Gaussian mass.
4. `exists_compact_gaussianLarge_subset_candidateUnion` uses inner
   regularity to choose, for every real `eta > 0`, a compact `head` contained
   in the literal candidate union with

   `affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta`.

5. `exists_gaussianLarge_compactHead_with_thickening` feeds that exact compact
   head to the existing compact-thickening theorem and obtains `delta > 0`
   with

   `thickening delta head ⊆ affineC1LivePhysicalCandidateUnion ...`.

This avoids the false setwise assertion that relative-interior safe cores
contain allocation-boundary points.  Only the already proved `H¹`-nullity of
those points is used.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineSafeCoreGaussianCompactHead20260924.lean
```

The command exits successfully.  The four exported theorem checks report
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

