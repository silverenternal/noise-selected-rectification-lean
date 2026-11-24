# N1 same-chart fixed-slice area middleware — semantic audit (2026-09-24)

## Object identity

All map-bearing clauses use exactly
`inverseTangentSlice data hclean x`.  The `base` is the second coordinate of
the same `rankSelectedOrthogonalProductChart` at `x`; `r` is one half of the
minimum of the three producer radii.  Therefore each requested `cell` lies in
the area-formula closed ball, the injectivity/Jacobian closed ball, and the C¹
open ball at the same time.

The source measure and the image measure use the same dimension
`n = finrank ker(D derivativeRangeResidual_x)`.  The image density is
`inverseTangentSliceMetricJacobian`, namely the rectangular `normDet` of the
slice derivative.  The proof does not replace it by the ambient determinant
from `P2NSRSEuclideanInverseCOV`, and does not replace it by
`data.normalGram`.

## Hypothesis-to-conclusion check

`exists_posRadius_owned_areaSqueeze_neighborhood` supplies literal ownership,
slice injectivity, and strict positivity of the metric Jacobian.  The C¹ ball
gives the pointwise strict derivative and hence continuity on every subcell.
Positive `normDet` supplies derivative injectivity through Mathlib's
`normDet_ne_zero_tfae`.  The final equality is exactly the already checked
fixed-slice area theorem on the same subcell.

Thus this is an unconditional interface relative to the existing NSR-S
skeleton, clean compatibility, local ownership, literal stratum point, and
canonical finite-dimensional Borel instances.  It does not add a caller
hypothesis disguising an area formula.

## Excluded inferences

The theorem has no normal-coordinate integration variable, noise parameter,
likelihood, prior, `closedGridDerivedIntrinsicGqIntegrand`, allocation index,
or countable union.  It proves neither normal rescaling nor `dH / normalGram`,
nor any `G_q` integrability transfer, normal-tube COV, countable assembly,
global Hausdorff identity, evidence bound, or posterior limit.

The later `actualZeroSlice` and weighted `dH / normalGram` modules remain
separate physical re-expression consumers.  Their use cannot turn this
tangential fixed-slice interface into a coarea theorem.
