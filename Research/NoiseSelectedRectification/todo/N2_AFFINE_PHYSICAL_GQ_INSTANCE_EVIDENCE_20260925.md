# N2 affine physical Gq instance evidence (2026-09-25)

This evidence records the strongest currently checked affine specialization of
N2's physical-majorant route. It is a concrete literal-cell result, not a
closure of the promoted canonical allocation interface.

## Kernel artifacts

* `N1AffineTangentGaussianIntrinsicGq20260924.lean`
* `N1AffineTangentGaussianPhysicalIntrinsicClosure20260924.lean`
* `G2_2AffineC1AlignedDeterminantBound20260924.lean`

The first module proves, on the literal horizontal affine zero fibre whose
normal Gram is one,

```text
affineTangentGaussianEnvelope t
  ≤ affineHorizontalIntrinsicGqWeight q t
```

for every `q,t`, and transports this inequality to pair-owned,
disjointified, and encoded tangent bases.  The second module combines this
with the exact affine fibrewise physical COV and the finite normal-window
constant to prove

```text
∫⁻ z in ⋃ p, affineTangentGaussianPhysicalPairCell ... p,
  affineExplicitFibrewisePhysicalWeight qPhysical z
≤ affineUniformNormalDeterminantConstant R * intrinsicMeasure q ... zeroFibre.
```

The determinant-bound module supplies a same-cell refinement for selected
C1-local inverses: after halving the affine square, the exact selected inverse
Jacobian determinant is bounded by one finite `H` on every frozen-Haar
preimage.  Its proof is compactness plus continuity on the closed half-square.

## Scope boundary

These are genuine affine physical-cell/Gq consumers. They do not prove the
missing generic N2 statement. In particular they do not:

1. identify an arbitrary `disjointifyCover` promoted allocation cell with an
   inverse-chart image;
2. instantiate a common physical `Spec` for the generic allocation;
3. identify the affine global chart with the strict-IFT selected canonical
   source; or
4. supply the countable small-noise posterior assembly.

The generic physical `G_q` and chart-image interfaces therefore remain
`in_progress`/`blocked` in `todo.json`; this file is evidence for the affine
calibration only.

## Replay

The determinant artifact has a focused replay:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1AlignedDeterminantBound20260924.lean
```

It passes with no `sorry`, `admit`, or `sorryAx`; its declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.  The two N1 affine consumers
are registered in `lakefile.lean` and have the same trusted-boundary policy.
