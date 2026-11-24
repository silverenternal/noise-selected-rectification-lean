# G2-2 canonical slice-charge tail transfer

Date: 2026-09-14

## Checked atom

`P2NSRSCanonicalSliceTailTransfer.lean` proves
`uniformTail_of_local_canonicalSliceCharge_bound`.

It takes the existing, literal canonical allocation and the existing global
`HasClosedGridIntrinsicGqBudget`.  If a local geometric estimate proves, for
each physical allocated cell `n`,

```text
contribution(parameter,n) <= C * sliceCharge(n).toNNReal,
```

with nonnegative contributions and `C >= 0`, then there is one finite head
`N` such that every parameter has tail strictly below any prescribed positive
`eta`:

```text
sum_{n >= N} contribution(parameter,n) < eta.
```

The proof derives summability from the actual canonical allocated stratum
slices through
`P2NSRSCanonicalSliceCharge.summable_sliceCharge_toNNReal`; it adds no
free sequence, replacement allocation, or summability hypothesis.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean
```

passed.  Its axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.

## Boundary of the result

This does not prove `hlocal_charge`.  That premise is precisely the missing
nonlinear coarea/change-of-variables comparison from the ambient Borel cell
to the same allocated Hausdorff slice, including the normal-Jacobian factor.
The theorem therefore closes the countable-tail bookkeeping conditional on
the correct local estimate, but does not promote G2-2.

## Why finite multiplicity does not close the gap

The selected allocation is produced by a countable Lindelof subcover and a
surjective enumeration before least-index disjointification.  Existing
definitions give no injectivity or uniform bound on the fibre of
`nearLevelCanonicalAllocationLabel`.  The generic result
`P2NSRSOwnerMultiplicity.no_uniform_owner_multiplicity_unit` proves that an
owner label alone cannot entail a uniform finite multiplicity for an
arbitrary natural-indexed family, even with one owner.  Thus multiplying one
stratum mass by a claimed number of canonical descendants would add an
unproved geometric condition and cannot be used for G2-2.

The direct same-cell charge inequality above is the appropriate remaining
bridge target.
