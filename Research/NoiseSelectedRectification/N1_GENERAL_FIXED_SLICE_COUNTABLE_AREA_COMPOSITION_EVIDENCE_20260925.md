# General N1 fixed-slice countable area composition (2026-09-25)

## Checked composition

The theorem

```text
VPSP.N1GeneralFixedSliceCountableAreaComposition20260925.
  exists_countable_actualZeroSlice_compactBall_area_assembly
```

applies the literal compact-cell certificate at every member of a countable
family of owned general-N1 centres.  It chooses a positive radius for every
centre and retains, on every resulting closed tangent ball:

- compactness and Borel measurability;
- continuity and injectivity of the actual inverse zero slice;
- strict differentiability and injectivity of its derivative;
- literal stratum ownership; and
- the exact normal-Gram Hausdorff area identity.

Given a common tangent-kernel dimension, it then feeds the image cells into
`G2_1RefinedZeroFibreGenericAreaAssembly20260921.
euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_cells`.  Stratum
ownership proves that every image cell is contained in the literal zero
fibre.  Compactness and continuity prove that every image cell is Borel.
Consequently, pairwise disjointness and coverage yield

```text
euclideanHausdorffMeasure n data.zeroFibre
  = sum over i of the checked normal-Gram integral on compact tangent ball i.
```

This is a direct composition of the actual map, actual compact cells, and the
existing countable Hausdorff assembler.  No affine calibration or auxiliary
map is used.

## Earliest remaining obstruction

The local area certificate does not imply that independently selected full
compact-ball images form a global partition.  The exact missing geometric
declaration is the conjunction appearing as the final premise of the new
theorem:

```text
Pairwise (onFun Disjoint (fun i => actualZeroSlice ... '' closedBall ... (r i)))

data.zeroFibre ⊆
  union i, actualZeroSlice ... '' closedBall ... (r i)
```

The countable ownership cover supplies disjoint ambient ownership cells, but
it does not identify those ambient cells with the complete images of the
locally selected compact tangent balls.  Existing refined assembly modules
avoid that stronger assertion by constructing measurable tangent *subcells*
whose images are the zero-fibre restrictions of disjoint ambient cells.
Therefore no further conclusion about a full-ball image partition follows
from the compact-cell certificate alone.

The common-dimension hypothesis is also necessary for the displayed global
identity to use one Hausdorff measure.  Existing normal-rank-piece assembly
handles varying ranks separately.

## Kernel check

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1GeneralFixedSliceCountableAreaComposition20260925.lean
```

Output:

```text
'VPSP.N1GeneralFixedSliceCountableAreaComposition20260925.exists_countable_actualZeroSlice_compactBall_area_assembly'
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` and no custom axiom.  No registry or ledger file was
modified.
