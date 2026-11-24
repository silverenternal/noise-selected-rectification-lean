# N1 global assembly boundary blueprint (2026-09-24)

## Target

Determine whether the newly checked compact-cell theorem
`N1NormalIntegrabilityTransport20260924.exists_owned_actualLiveSliceWeight_integrableOn`
can be promoted to global actual-slice integrability from the present NSR-S
interfaces.

## Atomic test

Formalize the minimal countermodel: a countable family of compact cells can
make a fixed density integrable on every cell while that density remains
non-integrable globally.  This isolates the missing premise as a summable
cell charge (or an equivalent global finite-mass statement), rather than a
further local area or continuity lemma.

## Scope boundary

The test is measure-theoretic and does not instantiate an NSR-S fibre.  It
therefore does not disprove a strengthened NSR-S theorem with a global
intrinsic budget; it proves that the current local N1 conclusion alone cannot
supply its global premise.  The next producer must establish a same-cell
comparison with the existing `sliceCharge` and use
`P2NSRSCanonicalSliceTailTransfer`, or derive an equivalent finite global
Hausdorff mass from the declared budget.
