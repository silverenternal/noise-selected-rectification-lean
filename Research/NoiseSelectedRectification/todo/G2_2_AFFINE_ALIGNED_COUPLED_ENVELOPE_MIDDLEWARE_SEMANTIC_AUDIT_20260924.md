# G2-2 affine aligned coupled-envelope middleware semantic audit (2026-09-24)

## Verdict

`passed` for the conditional middleware theorem.  The live-density producer
remains open.

## Literal-object audit

| Object | Producer / use | Verdict |
|---|---|---|
| aligned package | the same `P : AffineAlignedFirstNormalTubeCell q hnonescape` throughout | identical |
| physical cell | `P.cell` in `canonicalOwnedBaseFootprint` and `affineBaseFootprint` | identical |
| centre | `P.R.A.allocation.anchored.center 0` in the selected derivative equivalence and both subtype spaces | identical |
| live density | caller's `rho` under the literal selected `euclideanRankSelectedProductDerivativeEquiv` | retained, not replaced |
| normal domain | the caller's same `normalWindow` in the premise and conclusion | identical |
| normal scalar | `lineToScalar (p.1 : Line)` | exact coercion from the selected range subtype |
| tangent scalar | `(planeToPair (p.2 : Plane)).1` | exact horizontal coordinate of the selected kernel subtype |
| coefficient | `P.R.c 0`; base scale is `min (P.R.c 0) 1` | same coefficient, bounded by construction |

The theorem never rewrites the live selected density as
`affineRawFrozenSeed affineGlobalProductWithLpEquiv`.  The only density bridge
is the explicit hypothesis `hlive` on the exact consumer domain.

## Independent-envelope mismatch

`G2_2AffineAlignedNormalWindowIntegral20260924` defines a centred intrinsic
norm envelope on its chosen normal ball.  This module defines the rescaled
scalar envelope

```text
(min (P.R.c 0) 1)⁻¹ * affineNormalEnvelope (lineToScalar a).
```

They are distinct Lean terms and are not identified here.  Consequently the
normal-integral certificate for the centred intrinsic envelope cannot be fed
to this middleware without an additional pointwise/integral comparison.

## Claims excluded

- no unconditional live/frozen envelope;
- no equality between the selected live inverse-COV density and the global
  raw seed;
- no cylinder saturation;
- no complete normal-tube charge closure;
- no generic G2, posterior-tail, novelty, or publication claim.

This module does prove a finite integral bound for its own zero-centred
normal ball and scaled scalar envelope.  That result must not be substituted
for the independent centred intrinsic-envelope theorem without a literal
window/envelope equality or comparison.
