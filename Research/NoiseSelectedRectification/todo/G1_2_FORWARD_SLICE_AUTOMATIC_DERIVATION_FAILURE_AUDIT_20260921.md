# G1-2 forward slice-image automatic-derivation failure audit (2026-09-21)

**Disposition:** `failed` for one precise proposed inference; G1-2 and G2-1
remain `in_progress`.

## Proposed inference retired

The retired route was:

```text
least-index/disjoint near-level allocation
+ Borelness/disjointness/owner-incidence facts
⇒ allocatedPiece ⊆ actualZeroSlice(owner) '' tangentCell.
```

This is specifically the *forward* inclusion required by
`G1_2AllocatedForwardSliceForcesFibrePurity20260921` to derive ambient fibre
purity.  It is not supplied by the present allocation primitives.

## Kernel-checked countermodel

`P2FiniteLeastIndexAllocationObstruction.lean` defines two open product
sources and their least-index second cell

```text
U0 = (-2,2) × (-1,1)
U1 = (-1,1) × (-3,3)
D1 = U1 \ U0
zeroFibre = ℝ × {0}.
```

It proves that `D1` has positive volume and `D1 ∩ zeroFibre = ∅`.
`P2NSRSAllocatedPieceActualZeroSliceObstruction.lean` proves both that a
local actual NSR-S zero-slice image lies in the literal zero fibre and the
new direct consequence

```text
D1_not_subset_image_of_zeroFibre_valued_map :
  range f ⊆ zeroFibre → ¬ D1 ⊆ f '' Set.univ.
```

Thus the exact forward inclusion cannot be a theorem of least-index
allocation facts alone: its conclusion is false for the checked least-index
cell, while every actual local zero-slice image has the required
zero-fibre-valued property.  The older equality obstruction is consequently
strictly weaker than the direct result above.

`G1_2OwnerIncidenceFibrePurityCountermodel20260918.lean` independently shows
that cell/owner incidence and equality of the fibre restriction do not repair
this gap.  Together these results rule out deriving the forward inclusion
from the currently exposed allocation, Borel, disjointness, and owner
incidence interfaces.

This is a logical boundary for those interfaces, not a counterexample to the
full NSR-S hypotheses.  A live successor must add a separately proved
ambient-to-slice transport statement, or work with zero-fibre restrictions
and independently establish their chart realization.

## Validation

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceActualZeroSliceObstruction.lean
lake env lean Research/NoiseSelectedRectification/G1_2OwnerIncidenceFibrePurityCountermodel20260918.lean
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedForwardSliceForcesFibrePurity20260921.lean
```

All passed on 2026-09-21.  The printed closure of the new direct theorem has
only `propext`, `Classical.choice`, and `Quot.sound`; it has no `sorryAx` or
custom axiom.
