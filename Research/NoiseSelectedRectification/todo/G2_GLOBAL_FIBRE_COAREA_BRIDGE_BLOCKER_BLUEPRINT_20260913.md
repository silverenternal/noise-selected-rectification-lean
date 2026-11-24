# G2-1 Global fibre-measure/coarea bridge blocker blueprint

## Objective

Transfer the local COV identities on the countable allocated cells to a global
bound by the intrinsic closed-grid `G_q` stratum masses.

## Available inputs

- `P2NSRSLocalCOVCell.lean`: measurable local embeddings, measurable images,
  and square change-of-variables on each source.
- `P2NSRSNearLevelFrozenGramInterface.lean`: a disjoint countable allocation
  and a measurable labelled zero-fibre slice decomposition.
- `P1RectangularNormalGram.lean`: the linear normal-Gram area coefficient.
- `P2LocalMeasureComparison.lean`: countable measurable-cover comparison.

## Required bridge

For the unchanged allocated cells, derive a physical near-level integral
estimate charged to the intrinsic Hausdorff budget using a justified base
projection or charge redistribution. Prove its overlap/measure accounting,
identify the actual inverse/tangent coefficient with the live reciprocal
normal-Gram Hausdorff density, and sum the estimates. The sum must be bounded
by the single intrinsic `G_q` budget. Do not assume own-zero-slice domination:
the proved empty-slice obstruction is a necessary condition for that route.

## Blocking obligations

1. A global measurable fibre/coarea disintegration (or equivalent sum of
   cellwise Hausdorff identities) is absent.
2. `NSRSFibreSkeleton.normalGram` is already derivative-defined, and its
   fixed-rank/owned-slice continuity is now proved. The missing identification
   is the actual nonlinear inverse/tangent Hausdorff coefficient, including
   all coordinate Haar and normal integration factors.
3. The local cells overlap the off-fibre near-level region, while the intrinsic
   budget lives on exact strata; an allocation ownership/energy argument is
   missing to charge each physical cell exactly once.

No theorem is promoted until these three obligations are supplied.
