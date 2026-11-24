# G1-2 compact-core coverage gap counterexample (2026-09-18)

## Result

`G1_2CompactCoreCoverageGapCounterexample20260918.lean` kernel-checks the
minimal failed inference behind the current compact-core rectangle route.
There are sets `K`, `A`, `Z` and a finite family `R n` such that

```text
IsCompact K
K ⊆ Z
K ⊆ ⋃ n ∈ Finset.range 1, R n
¬ (A ∩ Z ⊆ ⋃ n ∈ Finset.range 1, R n).
```

The concrete model is

```text
K = {0},  A = {0,1},  Z = univ,
R 0 = {0},  R (n+1) = ∅.
```

Thus a finite physical-rectangle cover of a compact literal zero-fibre core
does not imply coverage of the larger allocated zero-fibre piece.  This is
exactly the extra premise used by
`allocated_zeroFibre_pointwise_finset_rectangle_witness` and by the
conditional allocated-rectangle bridge; the premise cannot be synthesized
from compactness and core coverage alone.

## Scope and gate disposition

The model is intentionally pure set theory, not an NSR-S instance.  It does
not rule out a future theorem deriving allocation containment from additional
NSR-S geometry.  It does establish that the currently exported compact-core
cover and near-level allocation inclusions are logically insufficient for that
containment.  Therefore the unconditional G1-2 allocated-to-rectangle bridge
remains `in_progress`; no parent gate is promoted.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2CompactCoreCoverageGapCounterexample20260918.lean
```

The declarations report only the standard Lean kernel axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
