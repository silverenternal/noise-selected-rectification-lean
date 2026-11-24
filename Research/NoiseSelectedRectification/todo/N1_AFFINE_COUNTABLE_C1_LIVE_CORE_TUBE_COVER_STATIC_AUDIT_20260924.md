# N1 affine countable C1/live core-tube cover — static audit (2026-09-24)

## Scope

Second-stage affine/noncompact work only. This module does not use or claim
progress from QTDS or the preceding JMAA-stage manuscript.

## Defect closed

The earlier construction selected a countable subcover of raw physical
tubes. The exact live-COV closure theorem then shrank each selected tube.
Such post-selection shrinking does not preserve the covering statement.

`N1AffineCountableC1LiveCoreTubeCover20260924.lean` changes the order:

1. start from each literal safe-core point `x`;
2. build the same-child raw tube centred at `x`;
3. apply `exists_affinePair_refinement_exact_live_measureCOV`;
4. use the retained-allocation equality to prove that the refined tube is
   still centred at `x` and hence still contains `x`;
5. apply Lindelof only to these refined open cells.

## Literal-object audit

For every selected active triple `(p,n)`, one and the same typed tube supplies:

- the physical candidate set;
- membership in the countable cover;
- `HasAffineAllChildMeasurableSubsetCOV`;
- positive square radius;
- `AffineSameCrossImageAreaCertificate ... 0 p.2`.

The external child is not transported or relabelled. It remains definitionally
`p.2` through the monotone restriction used by the C1/live-COV refinement.

## Main declarations

- `exists_affineCorePointExactLiveTube`
- `corePoint_mem_exactLiveTube`
- `exists_affinePairCountableExactLiveTubeCover`
- `HasAffineC1LiveCoreTubeActiveCOV`
- `hasAffineC1LiveCoreTubeActiveCOV`
- `iUnion_coreCrossImage_subset_iUnion_C1LiveTripleCandidate`
- `active_C1Live_triple_has_literal_child_areaCertificate`

## Evidence status

Root added the exact core-cross-image namespace and explicit dependent
arguments in the global union, then replayed with `lake env lean`.  The module
passes with only `propext`, `Classical.choice`, and `Quot.sound` and is
registered.

The next composition step should rebuild the owned-restriction triple family
from `affineC1LiveCoreTubeTripleCandidate` and
`activeAffineC1LiveCoreTubeCOVData`. This new family closes its active-COV
premise by `hasAffineC1LiveCoreTubeActiveCOV`; it must not be mixed with the
older pre-refinement `affineCoreTubeTripleCandidate` family.
