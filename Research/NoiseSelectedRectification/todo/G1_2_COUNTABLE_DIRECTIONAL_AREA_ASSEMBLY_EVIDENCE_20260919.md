# G1-2/G2-1 countable directional area assembly (2026-09-19)

## Checked artifact

`G1_2CountableDirectionalAreaAssembly20260919.lean` registers
`VPSP.G1_2CountableDirectionalAreaAssembly20260919.exists_countable_directional_physicalBase_area_assembly`.
The theorem combines the local owner-cell/normal-window bridge with countable
one-time physical-base charge and the fixed normal-Gram area formula.  It
requires, for every rectangle index, a measurable tangent cell in one common
local ball and the two directional inclusions.  It consequently proves an
exact `tsum` Hausdorff-area identity for the *physical base*.

The directional inclusions remain explicit hypotheses; this is not a claim
that bare NSR-S allocation cells are saturated chart images.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G1_2CountableDirectionalAreaAssembly20260919.lean
```

The declaration reports only `propext`, `Classical.choice`, and `Quot.sound`
(`sorryAx` absent).  It is imported by `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

## Status

`G1-2/G2-1`: `in_progress`.  The theorem closes the countable composition
under supplied directional witnesses; obtaining those witnesses from the
general NSR-S construction remains open.
