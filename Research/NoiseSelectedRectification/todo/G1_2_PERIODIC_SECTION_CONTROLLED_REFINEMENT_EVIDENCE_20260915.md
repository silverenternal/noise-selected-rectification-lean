# G1-2 periodic section-controlled refinement

Date: 2026-09-15

Status: **passed as a kernel-checked positive subclass atom.** General G1-2
and G2-2 remain `in_progress`.

## Statement and proof blueprint

For the explicit periodic mixed-codimension witness, retain the physical
owner cells already constructed in
`P1PeriodicMixedCodimensionPhysicalAllocation.lean`.  Define the normal
section of owner `i` over horizontal coordinate `t` by

```text
S_i(t) = { v : (t,v) belongs to owner cell i }.
```

The section-controlled reconstruction is then exactly the original owner
cell.  The proof uses the existing pairwise-disjoint physical allocation and
its proved `periodicMixedEnergy <= 1/16` coverage:

1. extensionality reconstructs each physical cell from its normal sections;
2. the inherited allocation gives pairwise-disjoint owners;
3. every low-energy point therefore has one and only one owner;
4. intersecting with the low-energy set gives exact low-energy reassembly;
5. the internal low-energy remainder is empty, and the established cemetery
   estimate gives the exterior energy barrier `1/16`.

## Kernel-checked result

`G1_2_PERIODIC_SECTION_CONTROLLED_REFINEMENT_20260915.lean` proves:

```text
periodicSectionControlledCell i = periodicTubeCell 0 i;
Pairwise Disjoint periodicSectionControlledCell;
{E <= 1/16} = union_i periodicLowEnergySectionOwner i;
periodicLowEnergySectionRemainder = empty;
z outside union_i periodicSectionControlledCell i implies 1/16 <= E(z).
```

The explicit section formula distinguishes the sheet from the isolated
owners.  In particular, an isolated owner is active only on its horizontal
interval, whereas the sheet has the fixed normal interval.  Thus ownership
is at an ambient point, not a false base-only partition.

## Scope and retirement boundary

This is a genuine result for the declared periodic residual and its derived
physical allocation.  It does not construct a common tangent-base owner,
literal Hausdorff-charge transfer, or a general NSR-S refined incidence map.
The generic least-index countermodels remain outside its hypotheses, so this
does not close G1-2 or G2-2.  Its usable contribution is an explicit positive
test case in which the internal low-energy remainder obstruction is absent.

## Verification

```sh
lake build Research.NoiseSelectedRectification.G1_2_PERIODIC_SECTION_CONTROLLED_REFINEMENT_20260915
lake env lean scripts/NSRTrustedBoundary.lean
```

The listed declarations print only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.
