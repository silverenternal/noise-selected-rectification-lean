# N1 affine tangent Gaussian to intrinsic G_q evidence (2026-09-24)

## Status

`passed_scoped` by focused replay.

## Artifacts

- Blueprint:
  `todo/N1_AFFINE_TANGENT_GAUSSIAN_INTRINSIC_GQ_BLUEPRINT_20260924.md`
- Lean source:
  `N1AffineTangentGaussianIntrinsicGq20260924.lean`
- Semantic audit:
  `todo/N1_AFFINE_TANGENT_GAUSSIAN_INTRINSIC_GQ_SEMANTIC_AUDIT_20260924.md`

## Implemented theorem chain

1. `measurable_affineHorizontalIntrinsicGqWeight`
2. `affineTangentGaussianEnvelope_le_affineHorizontalIntrinsicGqWeight`
3. `affineTangentGaussianEnvelope_le_intrinsicGq_on_pairBase`
4. `affineTangentGaussianEnvelope_le_intrinsicGq_on_pairDisjointifiedBase`
5. `affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedBase`
6. `affineTangentGaussianEnvelope_le_intrinsicGq_on_encodedOwner`
7. `lintegral_affineTangentGaussianEnvelope_encodedOwner_le_intrinsicGq`

## Static evidence

- The source reuses the registered `affineTangentGaussianEnvelope` rather
  than introducing a second lookalike weight.
- The right side evaluates the literal complete closed-grid intrinsic
  integrand at `affineSheetHorizontalParam t`.
- The proof explicitly rewrites the normal Gram to one and invokes the
  principal-term lower-bound theorem.
- Every restricted theorem retains the original pair or natural encoded
  owner in its membership hypothesis.
- The integrated statement uses the identical encoded owner on both sides.
- No `sorry` or `admit` occurs in the new source.
- Static whitespace validation passes for the new artifacts.

## Focused replay

Passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineTangentGaussianIntrinsicGq20260924.lean
```

Every printed theorem audit reports only:

```text
propext
Classical.choice
Quot.sound
```

The subsequent full registered-tree and trusted-boundary replays passed.
