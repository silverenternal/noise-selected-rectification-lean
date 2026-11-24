# N1 uniform owned-posterior convergence evidence (2026-09-24)

## Ambient eventwise convergence

`N1AffineUniformOwnedPosteriorConvergence20260924.lean` names the normalized
fixed owned-source sum as `affineUniformNormalizedOwnedSource`.  This is a
measure on the original affine ambient plane.

For every measurable ambient event `S`, theorem
`tendsto_actualResidualPosterior_sub_affineUniformNormalizedOwnedSource_zero`
proves

```text
| actualResidualPosterior.real S
    - affineUniformNormalizedOwnedSource.real S | -> 0
```

as `epsilon → 0+`.

The proof uses the literal equality
`affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior`
to replace the owned-source sum by restriction and renormalization of the
actual posterior on the same `affineUniformCandidateUnion`.  It then applies
the fixed-candidate restriction error convergence.  No older moving union is
introduced.

## Exact target pushforward

The file separately names:

- `affineUniformOwnedPiecewiseMap`, from the ambient plane to the registered
  common owned target space;
- `affineUniformNormalizedOwnedTarget`, a measure on that target space.

Theorem `map_affineUniformNormalizedOwnedSource_eq_target` packages
`affineUniform_normalizedGlobalPackage.normalized_map_eq` as the exact
measure identity

```text
map affineUniformOwnedPiecewiseMap affineUniformNormalizedOwnedSource
  = affineUniformNormalizedOwnedTarget.
```

Theorem
`map_conditionedActualPosterior_eq_affineUniformNormalizedOwnedTarget`
also rewrites the source as the actual posterior conditioned on the fixed
candidate union.  These are cross-space pushforward identities.  The
eventwise convergence theorem remains entirely in the ambient plane, so no
ambient event is compared with an event in the tagged target space.

## Verification

Focused compilation from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformOwnedPosteriorConvergence20260924.lean
```

All three exported `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
