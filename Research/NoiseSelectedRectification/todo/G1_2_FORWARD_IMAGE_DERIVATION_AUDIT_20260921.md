# G1-2 forward allocation-to-slice derivation audit (2026-09-21)

Status: **blocked at the allocation-to-local-image containment; no theorem was registered.**

## Definitions replayed

The candidate ambient piece is definitionally:

    nearLevelAllocatedRectanglePiece rectangle i
      = nearLevelCanonicalAllocatedRegion ∩ disjointifyCover rectangle i.

The canonical region is a union of disjointified open canonical sources. Its exported geometry is only:

    nearLevelCanonicalAllocatedRegion ⊆ canonicalPhysicalRegion
    zeroFibre ⊆ nearLevelCanonicalAllocatedRegion.

The second inclusion has the direction needed to retain the fibre while restricting an allocated piece. It does not put an allocated piece in the fibre, nor in one source/chart.

For an owned source x, the actual local slice has the independently checked direction:

    actualZeroSlice(x) '' cell ⊆ zeroFibre

when cell is measurable and lies in its positive tangent ball. The common-window theorem constructs a measurable tangent section and its Hausdorff/normal-Gram formula for every Borel B after the explicit premise:

    B ⊆ actualZeroSlice(x) '' closedBall p0.snd q.

## Strongest current route

Put:

    B_i = nearLevelAllocatedRectanglePiece rectangle i ∩ zeroFibre.

The exact identity canonicalOwnedPhysicalBase(piece i) = B_i is already kernel-checked. For a fixed source/chart, the strongest usable specialization of the common-window result is:

    MeasurableSet B_i
    B_i ⊆ actualZeroSlice(x) '' closedBall p0.snd q
    -------------------------------------------------
    ∃ measurable cell ⊆ closedBall p0.snd q,
      actualZeroSlice(x) '' cell = B_i,
      with the exact Hausdorff/normal-Gram area formula.

This is an explicit single-source, local-cylinder theorem route. The second premise is not a harmless choice of coordinates: it is the proposed forward image conclusion itself, restricted to the physical base. No current definition produces it.

## Whole-piece route fails; physical-base route remains conditional

The allocation is built from ambient near-level sources before restricting to the target fibre. It may retain off-fibre normal points. In contrast every local actual-zero-slice image is fibre-valued. Thus even the stronger ambient claim:

    allocatedPiece ⊆ actualZeroSlice(x) '' cell

would force allocatedPiece ⊆ zeroFibre; the existing theorem exists_owned_forward_slice_realization_forces_allocated_fibre_purity checks precisely that implication.

This is not merely an absent API lemma. The checked least-index model gives a nonempty allocated cell D1 disjoint from its zero fibre, and D1_not_subset_image_of_zeroFibre_valued_map proves it cannot be contained in any zero-fibre-valued image. Hence disjointification/owner incidence alone cannot yield the whole-piece forward direction.

Restricting to B_i removes this specific contradiction and is the correct G1-2/G2-1 route. It still requires a genuine chart-local containment of B_i in the selected actual-zero-slice image. The fixed-source theorem does not derive this condition from allocation, canonical-source membership, or a germ agreement.

## Exact next mathematical input

A new NSR-S geometric theorem must derive, for each desired physical-base piece and a selected source x, a **common cylindrical window containment**:

    allocatedPiece i ∩ zeroFibre
      ⊆ actualZeroSlice(x) '' closedBall p0.snd q

with q > 0, together with Borel control. A merely source-side inclusion, a germ equality of local inverses, or an ambient allocated-piece inclusion does not suffice. Once this containment is genuinely proved, the existing fixed-source section/area theorem closes the local G1-2/G2-1 atom without any additional unproved chart step.

## Evidence

- P2NSRSNearLevelPhysicalAllocation.lean, definitions and inclusions: lines 275–392.
- P2NSRSAllocatedRectangleIntersection.lean, piece definition: lines 30–52.
- P2NSRSAllocatedPieceZeroFibreRestriction.lean, exact physical-base restriction: lines 37–82.
- G1_2FixedSourceLocalActualSection20260921.lean, Borel local section conditional on the image containment: lines 20–74.
- G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean, forward image implies fibre purity: lines 34–91.
- P2NSRSAllocatedPieceActualZeroSliceObstruction.lean, local image fibre containment and the least-index non-containment obstruction: lines 35–114.

No status is promoted by this audit. G1-2 and G2-1 remain in_progress; the named containment is an open, model-specific obligation.

