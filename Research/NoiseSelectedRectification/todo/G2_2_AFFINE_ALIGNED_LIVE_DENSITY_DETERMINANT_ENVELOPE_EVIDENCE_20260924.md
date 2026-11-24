# G2-2 affine aligned live-density determinant-envelope evidence (2026-09-24)

## State

`passed_scoped`.

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.lean`

The kernel-checked atoms are:

* `affineSheet_gaussianWeight_le_one`;
* `affineAlignedLiveInverseCOVDensity_le_determinant_mul_prior`;
* `frozenHaarPulled_affineAlignedLiveDensity_le`;
* `affineAligned_liveDensity_productEnvelope_of_determinantBound`;
* `affineAligned_liveEnvelope_measurable`;
* `lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le`;
* `affineAlignedLiveNormalIntegralConstant_ne_top`.

The module has deliberately not been registered; the global ledger and
trusted registry remain untouched as required by the parallel-work boundary.

## Focused replay

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924.lean
```

Result: exit code `0`.

All five audited declarations report only the standard project axioms:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorryAx`.

## Exact advancement

The former premise “live frozen-Haar density is dominated by the chosen
coupled density” is reduced to one pointwise determinant bound for the actual
selected local inverse at the exact frozen-Haar preimages.  The resulting
constant normal envelope is measurable and integrable on the exact projected
normal window, while its constant tangent factor is the already checked
`alignedEnvelopeBaseScale P`, bounded by the exact retained coefficient.

## Open edge

Prove a finite `H` for the literal determinant on the displayed product
domain.  No raw/global density equality can substitute for that edge.
