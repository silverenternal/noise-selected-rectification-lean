# Semantic audit: affine aligned coupled Gaussian consumer (2026-09-24)

## Literal-object table

| Interface | Producer and consumer use the same object |
| --- | --- |
| physical cell | `P.cell` throughout |
| centre | `P.R.A.allocation.anchored.center 0` throughout |
| derivative equivalence | the selected derivative equivalence at that centre |
| live density | `affineAlignedLiveInverseCOVDensity P prior epsilon` |
| normal window | the cylinder projection `alignedNormalWindow P` |
| base set | canonical owned base footprint of `P.cell` |
| envelope | `affineAlignedNormalEnvelope P` |
| base weight | `affineAlignedBaseWeight P` |
| normal constant | `affineAlignedProjectedCoupledNormalConstant P` |
| charge indices | retained label `0`, canonical child `0` |

## Valid composition

The proof consumes the direct cylinder theorem, the exact coupled-envelope
certificate, and the separately proved equality between the scaled scalar
envelope and the intrinsic centred envelope.  The latter equality is what
licenses the integral bound on the projected window.

## Claims not made

- The projected window is not claimed equal to an auxiliary ball.
- The live inverse-COV density is not identified with a raw/global density.
- The live-to-coupled pointwise comparison remains an explicit premise.
- Local inverse-COV integrability and regularity are not inferred here.
- No generic G2, posterior, novelty, priority, or publication conclusion is
  asserted.

## Verdict

`passed_scoped`: this theorem removes all post-COV normal-tube interfaces on
the literal aligned cell.  The next analytic atom is the exact live-density
bound; the separate C1-refinement atom can remove the caller-supplied local
inverse agreement and C1 window.

The strengthened C1 consumer now performs that removal directly.  It still
uses `Q.P.cell`, `Q.P`'s centre, density, measures and `(0,0)` certificate;
only the square was shrunk when `Q` was constructed.
