# N1 affine pair-owned positive-mass witness audit (2026-09-24)

## Certified middleware

`N1AffinePairOwnedPositiveMassWitness20260924.lean` records the exact safe
placement rule for the registered single-cell positive live-mass witness.
For the literal pair `(0,0)`, `Nat.pair 0 0 = 0`; hence `disjointifyCover`
subtracts an empty earlier union and

```text
pairOwnedC1Cell candidate (0,0) = candidate (0,0).
```

Consequently, if a future `PairSpecificAffineC1CandidateAtlas` sets its first
candidate equal to the aligned witness cell and its source-measure family at
that same index equal to the witness's corrected measure, then:

- the owned cell is definitionally the same physical cell;
- `(0,0)` is a genuine active relative-interior pair, since inactive
  candidates are empty while the aligned cell contains its centre;
- corrected and live total masses are positive on that same witness; and
- the global assembly premise `∃ i, 0 < mu i univ` follows with `i=(0,0)`.

Focused Lean replay passed with only `propext`, `Classical.choice`, and
`Quot.sound`.  The module is registered in both `FlowAArchitectureProofs` and
the transitive trusted-boundary audit.

## Why arbitrary-index insertion is unsafe

At a general pair `p`, ownership replaces `candidate p` by that candidate
minus every earlier encoded candidate.  Existing results only prove
containment in the parent candidate.  They provide no lower bound on the
remaining measure, and an earlier candidate may cover the positive cell
entirely.  The repository already contains an exact instance of this loss:
`constantRadius_disjointifiedPositiveSquare_pair_zero_one_eq_empty`.

A least-positive-index argument would be safe only relative to one common
measure: earlier candidates would then be null, so their finite union would
be null.  The current global affine family uses index-dependent corrected
densities, centres, selected spaces and local maps.  No registered theorem
transfers positivity or nullity between those different component measures.
Thus that strategy does not currently produce the literal `mu_i` premise.

## Remaining producer obstruction

The new theorem is conditional on the exact placement

```text
G.candidate (0,0) = P.cell.
```

The registered aligned witness `P` is built around an independently selected
first-child centre.  A `PairSpecificAffineC1CandidateAtlas` over an arbitrary
old allocation `A` may use `(0,0)` only after proving an
`AffinePairRelativeInteriorCentre A ... (0,0)`, including membership of that
same centre in `affineAnchoredSliceImage A 0`.  No current theorem relates the
independently rebuilt aligned centre to row zero of arbitrary `A`.  Therefore
the unconditional global placement cannot yet be constructed.

The smallest remaining geometric producer may choose either of these exact
interfaces:

1. construct the global pair-specific atlas with the registered positive
   witness fixed as candidate `(0,0)` and prove the required row-zero
   relative-interior incidence; or
2. generalize pair ownership to a priority enumeration whose zero slot is a
   supplied active pair, while retaining the literal pair label in every
   local COV payload.

The first interface is smaller if the global atlas construction is still
open, because it requires no change to the registered ownership machinery.
