# N1 all-child owned-restriction COV: static evidence

## Scope and status

Second-stage N1/G2 only.  QTDS and the previous JMAA stage are excluded.

Lean draft:

`Research/NoiseSelectedRectification/N1AffineAllChildOwnedRestrictionCOV20260924.lean`

Status: **focused replay passed and registered**.  Root repaired only
namespace/application elaboration and replayed with `lake env lean`; all
printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
The next full serialized replay is pending for this enlarged batch.

## Hard result

For an `AffineAlignedNormalTubeCOVData P`, assume the already isolated full
all-child measure COV

```text
HasAffineAllChildMeasurableSubsetCOV P prior epsilon.
```

For every measurable `S ⊆ P.cell`,
`map_restrict_corrected_measurable_subset` proves the exact restriction
identity

```text
map P.physicalToSelected
  ((P.correctedExplicitCellMeasure prior epsilon).restrict S)
=
(P.liveSelectedCellMeasure prior epsilon).restrict
  (P.physicalToSelected '' S).
```

The proof uses four literal facts:

1. the corrected measure is a density over `volume.restrict P.cell`, hence is
   almost everywhere supported on `P.cell`;
2. the full COV commutes with restriction to a measurable selected target by
   `Measure.restrict_map`;
3. the retained common-window certificate places `P.cell` inside the source
   of the same local homeomorphism used by `physicalToSelected`;
4. local-homeomorphism injectivity and Lusin--Souslin make the image of every
   measurable `S ⊆ P.cell` measurable and recover
   `P.physicalSubset (P.physicalToSelected '' S) = S`.

Thus no zero-loss or full-cell equality is needed.

## Active triple closure

`activeAffineCoreTube_map_ownedCorrectedRestriction` specializes the theorem
to the literal active triple view and its literal least-owned cell.  The
owned-cell measurability and `owned ⊆ active view.cell` facts come directly
from the preceding triple ownership bridge.

This closes the restriction-stable local COV interface requested by the
physical triple family, conditional only on the analytic all-child COV for
that same active view.

## Global handoff

The draft also defines the dependent-Sigma common target for an arbitrary
family of all-child COV views, its measurable tagged local maps, and the
exact tagged target measure obtained from the restricted live image.
`map_affineAllChildOwnedCommonLocalMap` proves the termwise source-to-tagged
target pushforward needed by countable piecewise assembly.

`affineAllChild_ownedRestriction_piecewise_COV_package` performs that global
assembly.  Given measurable pairwise-disjoint cells, their containment in
the matching views, termwise all-child COV, a measurable fallback, positivity
and finite total mass, it proves source and tagged-target mutual singularity,
both normalized probability laws, and the exact normalized piecewise
pushforward.  Unlike the old caller, it uses the owned restricted corrected
measures as source components and never asks an owned cell to equal a full
overlapping tube.
