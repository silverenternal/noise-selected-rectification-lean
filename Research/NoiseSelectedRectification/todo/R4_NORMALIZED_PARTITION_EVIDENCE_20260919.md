# R4 normalized partition atom (2026-09-19)

`R4BranchAdaptedNormalizedPartitionAtom20260919.lean` adds two fixed-scale,
kernel-checkable identities under explicit positive floor/cap hypotheses:

* normalized masses of disjoint measurable windows add over their union;
* a measurable window and its complement have masses summing exactly to one.

The proof uses the already registered normalized probability bridge and
`MeasureTheory.setIntegral_union`; it makes no moving-scale, NSR-S, or
publication-priority claim.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedNormalizedPartitionAtom20260919.lean
```

`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.
