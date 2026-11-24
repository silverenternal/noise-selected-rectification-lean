# Pair-specific core candidate measurability evidence (2026-09-26)

## Closed producer atom

`N1AffinePairSpecificCoreMeasurability20260926.lean` proves that the
relative-interior core cross-images used by the pair-specific affine producer
are measurable with no new geometric premise.

The proof uses only literal existing fields:

1. every canonical allocation source is an open source;
2. the finite previous-source union is measurable;
3. its closure is closed;
4. the affine zero fibre is the measurable horizontal stratum;
5. each anchored slice image equals its measurable ambient allocation cell
   intersected with that zero fibre.

Consequently the candidate adapter
`affineCoreCrossImageAECandidateCover_of_boundary_null` no longer asks its
caller to provide candidate measurability. It retains only the genuine
producer inputs: boundary-nullity for the selected source measure and the
local COV/hereditary-subset payload on the same literal core candidates.

The same module also proves that a core cross-image is empty whenever its
pair has no relative-interior centre, by the existing
`nonempty_relativeInteriorCentre_of_mem_coreCrossImage` theorem. Thus inactive
pairs cannot contribute a hidden candidate component.

## Exact remaining boundary

This does not prove the local COV payload or the dimensional identity needed
to turn these H¹ core candidates into two-dimensional corrected physical
cells. It also does not infer an exact setwise cover from boundary-nullity;
the adapter remains an a.e.-cover object.

## Verification

Static implementation only in this turn. Root should run focused Lean replay,
then register the module and update the trusted-boundary ledger.

The module now also provides `affineCoreCrossImageH1AECandidateCover`: the
existing literal `euclideanHausdorffMeasure 1` boundary-null theorem is
instantiated directly, so the a.e. candidate-cover adapter no longer needs a
caller-supplied boundary-null proof for this source measure. Local COV and the
later physical measure identification remain explicit.
