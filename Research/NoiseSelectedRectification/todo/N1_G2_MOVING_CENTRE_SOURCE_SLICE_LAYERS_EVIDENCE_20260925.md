# Second-stage N1/G2 moving-centre source/slice evidence (2026-09-25)

Lean atom:

- `Research/NoiseSelectedRectification/P2NSRSMovingCentreSourceSliceLayers20260925.lean`

The chart slice condition is proved exactly equivalent to equality of the
ambient-valued frozen derivative-range projections.  On the previously
closed target-ownership layer, literal slice recognition is equivalent to
projected-fibre compatibility.  Since equality of original forward values
always implies projected equality, the sole failure mode is projected
equality together with unequal original forward values.

Two proper-space compact-exhaustion theorems prove Borelness of:

- universal moving-ball source inclusion when the moving chart source graph
  is open;
- projected-fibre compatibility when the ambient-valued frozen projection
  is jointly continuous.

The final theorem
`hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_jointPrimitives`
proves all full fixed-grid certificate layers Borel from exactly three joint
moving-centre primitives:

1. open graph of the pointwise rank-selected chart sources;
2. joint continuity of the ambient frozen range projection;
3. joint continuity of the canonical local-COV determinant.

The current C² API discharges continuity of `forward` and all properness and
compact-exhaustion requirements.  It does not discharge the first primitive,
because the IFT source is selected separately at every centre.  It also has
no theorem asserting continuity of orthogonal projection onto `range DF(x)`
on a fixed-rank centre piece, although that is the natural next fixed-rank
linear-algebra lemma.  Thus those two joint primitives are the exact remaining
obstruction; arbitrary measurable stratum membership is no longer one.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSMovingCentreSourceSliceLayers20260925.lean
```

Result: exit code `0`.  All `#print axioms` output contains only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx`.  No registry or ledger
file was changed.
