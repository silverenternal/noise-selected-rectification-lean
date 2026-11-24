# G1-2 compact rectangle allocated witness conditional evidence (2026-09-18)

`G1_2CompactRectangleAllocatedWitnessConditional20260918.lean` adds a kernel-checked conditional bridge for the remaining G1-2 allocation gap.

The theorem `allocated_zeroFibre_pointwise_finset_rectangle_witness` proves that, given an explicit inclusion of an allocated zero-fibre restriction into a finite rectangle union, every point admits a concrete finite rectangle index witness. The specialized theorem `nearLevelAllocatedPiece_zeroFibre_pointwise_finset_rectangle_witness` applies this to `nearLevelAllocatedRectanglePiece`.

Validation:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2CompactRectangleAllocatedWitnessConditional20260918.lean
```

The file elaborates successfully and its declarations report only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs. This is a conditional atom only: it does not establish the missing allocated-piece-to-rectangle containment, so G1-2 remains `in_progress`.
