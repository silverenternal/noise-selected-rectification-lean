# N1 normal-rank finite-noise reassembly evidence — 2026-09-25

Scope: second-stage `N1/G2` only.

Module:

- `N1NormalRankPartitionFiniteNoiseReassembly20260925.lean`

Kernel-checked results:

- `tsum_rankRestrictedCellMass_eq` partitions the indices of the existing
  certified allocation by the normal rank of their centres and proves
  `sum_rank (sum_cell restrictedMass) = sum_cell mass`.  Every cell has one
  natural-number rank, so no rank or stratum is counted twice.
- `HasNormalRankPureCells` isolates the additional pointwise interface needed
  to identify centre-rank grouping with the Borel point partition.
  `ambientCell_inter_rankPiece_eq` then proves that the literal allocated
  zero-fibre cell is unchanged by intersection with its centre's
  `zeroFibreNormalRankPiece`.  This property is not inferred from the current
  exact-owner record alone.  The theorem
  `hasNormalRankPureCells_of_exactOwned` derives it from that record plus the
  global `HasZeroFibreStratumDimensions` hypothesis already used by the
  allocation constructor, via rank-nullity.  Thus no second rankwise cover is
  required.
- `centre_normalRank_le_targetDim` proves that only ranks `0,...,m` can occur.
- `hasSameAllocationFiniteNoiseCellBound_of_rankFactors` replaces a local
  factor depending on the centre rank by the finite sum of the `m+1`
  realizable rank factors.
- `tsum_finiteNoiseMass_le_globalBudget_of_rankFactors` feeds that bound into
  the literal certified-allocation/one-`G_q` consumer.  It does not introduce
  a second cover or a per-rank copy of a stratum budget.
- `tsum_finiteNoiseMass_ne_top_of_rankFactors` needs finiteness only for the
  finitely many realizable rank factors and the existing intrinsic budget.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N1NormalRankPartitionFiniteNoiseReassembly20260925.lean
```

passed.  All seven printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

Typed remaining producer obligation:

```lean
forall i,
  finiteNoiseMass i <=
    rankFactor (data.normalRank (A.anchored.center i)) *
      allocatedPrincipalCharge data hclean stratumDim A owner i
```

The present local finite-noise theorem supplies this once the strengthened
geometry and a bound for `integratedFiniteNoiseFactor` are retained on the
same allocated cell.  This module proves the final cross-rank summation
middleware; it does not claim that those per-cell geometric producers have
already been constructed for the global allocation.

The existing `zeroFibreNormalRankPiece` Borel partition is therefore useful
for constructing rankwise local data, but it must not be used to create an
independent second allocation at the consumer: the certified allocation
already partitions the zero fibre globally.
