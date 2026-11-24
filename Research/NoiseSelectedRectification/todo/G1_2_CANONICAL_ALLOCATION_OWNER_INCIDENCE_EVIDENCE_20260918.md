# G1-2 canonical allocation owner/incidence evidence (2026-09-18)

## Verified Lean artifact

`G1_2CanonicalAllocationOwnerIncidence20260918.lean` imports only the trusted
near-level allocation and reciprocal-grid source modules.  The declarations
reported by `#print axioms` use `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs in this artifact.

The file proves:

1. `nearLevelAllocationOwnerIndex` and
   `nearLevelAllocationOwnerLabel` expose the literal canonical source label
   already selected by each existing allocation centre; no new atlas or
   allocation field is introduced.
2. Every allocated cell is contained in the reciprocal-grid source carried by
   its owner base (`nearLevelCanonicalAllocatedCell_subset_owner_source`).
3. Its zero-fibre restriction is contained in that owner's literal stratum
   (`nearLevelCanonicalAllocatedCell_inter_zeroFibre_subset_owner_stratum`).
4. The owner-incidence cell is Borel and equals the cell's literal zero-fibre
   restriction (`measurableSet_nearLevelOwnerIncidenceCell`,
   `nearLevelOwnerIncidenceCell_eq_zeroFibre_restriction`).
5. The incidence cells are pairwise disjoint, hence their cell-level overlap
   multiplicity is at most one.
6. `zeroFibre_eq_iUnion_nearLevelOwnerIncidenceCell` reassembles the whole
   literal zero fibre from these measurable incidence cells.

The owner map is a label on the countable allocation index.  This result does
not prove a measurable map from ambient points to base points, a uniform
radius/weight bound, an actual tangent-cell image realization, or a
Hausdorff/coarea identity.  Therefore it supplies the measurable physical
incidence/overlap component of G1-2 while leaving the allocated-image and
summable quantitative gaps open.

## Verification command

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/G1_2CanonicalAllocationOwnerIncidence20260918.lean
```

The command succeeds and prints no `sorryAx` dependency for the six
theorems listed above.  The module is registered in `lakefile.lean` under the
`FlowAArchitectureProofs` trusted boundary.

## Gate disposition

This is a G1-2 conditional geometric bridge, not a promotion of G1-2 to
`passed`.  The remaining parent-gate obligations are fixed-source image
coverage/realization and a model-specific summable quantitative envelope.
