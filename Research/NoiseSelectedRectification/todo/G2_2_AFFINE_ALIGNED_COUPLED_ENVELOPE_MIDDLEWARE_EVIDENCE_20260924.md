# G2-2 affine aligned coupled-envelope middleware evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.lean`

## Kernel replay

Command:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedCoupledEnvelopeMiddleware20260924.lean
```

Result: passed on 2026-09-24.

The printed axiom sets for

- `affineAligned_liveDensity_productEnvelope`;
- `affineAligned_coupledEnvelope_certificate`;
- `lintegral_affineAlignedNormalEnvelope_coupledWindow_le`;
- `affineAlignedCoupledNormalConstant_ne_top`

are exactly:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, `admit`, `axiom`, or `sorryAx` is present in the artifact.

## Proved content

- `alignedEnvelopeBaseScale P = min (P.R.c 0) 1` is positive and not top;
- the transported normal envelope and constant tangent weight are measurable;
- coupled square completion plus the explicit same-domain `hlive` premise
  yields the exact product-envelope premise of the aligned consumer;
- the tangent weight is pointwise at most the exact retained coefficient
  `P.R.c 0` on `affineBaseFootprint P.R.A P.cell 0`;
- one certificate theorem packages those four fields without changing `P`,
  its cell, centre, coordinate equivalence, footprint, or density.
- on `ball 0 P.squareRadius`, the scaled normal envelope has the explicit
  bound `(alignedEnvelopeBaseScale P)⁻¹ * volume (ball 0 P.squareRadius)`;
  this constant is not top.

## Remaining edge

The certificate is conditional on the selected live-density domination
premise.  To compose with the independent centred intrinsic normal-window
module, a literal window/envelope equality or comparison is still required.
Alternatively, a cylinder producer may use this module's own zero-centred
window directly.
