# G2-2 affine aligned coupled/projected-window handoff semantic audit (2026-09-24)

## Verdict

`passed` for the envelope identity and exact projected-window finite integral.

## Literal-object audit

| Object | Handoff use | Verdict |
|---|---|---|
| aligned package | one fixed `P : AffineAlignedFirstNormalTubeCell q hnonescape` | identical |
| centre | `P.R.A.allocation.anchored.center 0` in both dependent normal types | identical |
| normal window | cylinder producer's projection-defined `alignedNormalWindow P` | identical |
| scalar envelope | coupled middleware's `affineAlignedNormalEnvelope P` | identical |
| intrinsic envelope | normal-integral producer's `affineAlignedNormalEnvelope P` under its full namespace | identical |
| scaling | `(alignedEnvelopeBaseScale P)⁻¹` | identical |
| integral measure | `volume` on the same `SourceNormal` subtype | identical |

The proof derives the intrinsic centre's equality to zero from the actual
zero-fibre property of the anchored centre.  It proves the one-dimensional
norm/scalar formula directly and therefore obtains pointwise equality, rather
than comparing unrelated majorants.

## Window boundary

The result integrates over `alignedNormalWindow P`, the literal projection
used by the cylinder.  It does not rewrite this set as
`affineAlignedCoupledNormalWindow P = ball 0 P.squareRadius`.  No equality or
inclusion between those sets is claimed.  The separate ball result remains a
side certificate.

## Claims excluded

- no live-density-to-coupled-density domination;
- no physical inverse-COV instantiation;
- no replacement of the cylinder's projected window;
- no general G2, posterior-tail, novelty, or publication claim.

