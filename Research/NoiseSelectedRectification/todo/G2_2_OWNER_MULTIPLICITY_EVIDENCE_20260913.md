# G2-2 owner multiplicity evidence

`P2NSRSOwnerMultiplicity.lean` was checked with:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSOwnerMultiplicity.lean \
  -o /tmp/P2NSRSOwnerMultiplicity.olean
```

The theorem `sum_ownerFiber_budget_le_mul` builds successfully.  It proves
that a finite owner fibre of cardinality at most `m`, with each child budget
bounded by the owner budget, has total budget at most `m * ownerBudget label`.
This is conditional counting only: no NSR-S finite-fibre, owner-map,
localisation, or physical Gaussian estimate is proved here.  No `sorryAx` is
used.

The extension `summable_childBudget_of_owner_multiplicity` also builds. It
reassembles arbitrary finite child sets over their owner image and proves
both `Summable childBudget` and
`tsum childBudget ≤ m * tsum ownerBudget`, from a nonnegative summable owner
budget, the per-child bound, and a uniform finite owner-fibre bound.

`no_uniform_owner_multiplicity_unit` proves that the latter bound is
impossible for any `owner : ℕ → Unit`: `range (m+1)` violates a proposed `m`.
This matters because `nearLevelCanonicalAllocationLabel` in
`P2NSRSNearLevelFrozenGramInterface.lean:57` records only the stratum, not a
base cell. Even infinitely many empty allocation slots count as children in
this unweighted formulation. Thus finite multiplicity over *all* canonical
indices cannot be a general route, already for a one-stratum problem.
Restricting to nonempty/positive-budget children, refining the owner, or
assigning summable child charges requires new geometric evidence.

The focused replay log is `todo/G2_2_OWNER_MULTIPLICITY_CHECK_20260913.log`.
All three theorems report exactly `propext`, `Classical.choice`, and
`Quot.sound`. G2-2 remains in progress; this file supplies no physical
localisation or intrinsic Gaussian integral comparison.
