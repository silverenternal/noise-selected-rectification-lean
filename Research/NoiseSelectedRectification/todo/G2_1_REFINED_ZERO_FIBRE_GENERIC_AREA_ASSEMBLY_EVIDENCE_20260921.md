# G2-1 refined zero-fibre generic area assembly — 2026-09-21

## Checked artifact

`G2_1RefinedZeroFibreGenericAreaAssembly20260921.lean` proves exact countable
additivity for arbitrary Borel, pairwise-disjoint cells which are contained in
and cover the literal `zeroFibre`.  Its Hausdorff specialization replaces the
old `nearLevelAllocatedRectanglePiece`-bound assembly interface: supplied
local area identities now reassemble directly on refined zero-fibre cells.

## Scope

The theorem is deliberately measure-theoretic.  It does not assert that a
local chart supplies a cell, that the local normal-Gram identities have a
common dimension, or that a refined cell is an old near-level allocation
piece.  Those facts must be supplied by the local certificate and the refined
allocation composition.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/G2_1RefinedZeroFibreGenericAreaAssembly20260921.lean
```

passed.  The printed dependency closure contains only the standard Lean
foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
