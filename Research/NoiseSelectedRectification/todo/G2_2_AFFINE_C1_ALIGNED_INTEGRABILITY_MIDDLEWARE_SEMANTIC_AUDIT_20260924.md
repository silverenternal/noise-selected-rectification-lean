# G2-2 affine C1-aligned integrability middleware semantic audit (2026-09-24)

## Current verdict

`passed`.  The checked statements preserve the literal C1-aligned cell and
expose the remaining compact-containment and global-measurability boundaries.

## Literal-object audit

| Object | Use | Verdict |
|---|---|---|
| aligned package | one fixed `Q : AffineC1AlignedFirstNormalTubeCell q hnonescape` | identical |
| physical cell | exactly `Q.P.cell` | identical |
| physical density | `prior.normalizingConstant * gaussianWeight` times the literal residual likelihood | identical |
| coordinate chart | selected chart at `Q.P.R.A.allocation.anchored.center 0` | identical |
| derivative equivalence | selected `euclideanRankSelectedProductDerivativeEquiv` at the same centre | identical |
| local inverse | selected `euclideanRankSelectedProductCoordinateLocalInverse` at the same centre | identical |
| C1 window | `ball q0 Q.inverseRadius` retained by `Q` | identical |

The compact physical hull changes neither the integrated set nor density: it
is used only as a compact superset, after which integrability is restricted
back to `Q.P.cell`.

## Coordinate-integrability boundary

The exact coordinate set is open and measurable.  The proposed integrability
middleware requires a compact `K` satisfying

```text
selectedChart '' Q.P.cell ⊆ K ⊆ ball q0 Q.inverseRadius.
```

This premise is not inferred from boundedness plus pointwise `C¹` on the open
ball.  A continuous derivative can grow non-integrably toward an open-domain
boundary, so compact containment or a direct domination theorem is genuine
additional information.

## Product-measurability boundary

The current inverse-COV consumer requests global `Measurable` for the frozen
Haar density.  `Q.inverse_agreement_c1` supplies local `C¹` only on its inverse
ball and does not control the total fallback-defined inverse outside that
ball.  Therefore this node proves measurability of the exact coordinate set,
but does not claim global measurability of the live product density.

## Claims excluded

- no unconditional coordinate-integrability theorem from open-ball C1 alone;
- no global live-density measurability;
- no live-to-coupled domination;
- no generic G2 or posterior-tail conclusion.
