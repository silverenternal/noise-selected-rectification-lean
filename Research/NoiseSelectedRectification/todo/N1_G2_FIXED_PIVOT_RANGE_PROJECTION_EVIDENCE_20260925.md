# Second-stage N1/G2 fixed-pivot range projection evidence (2026-09-25)

Lean atom:

- `Research/NoiseSelectedRectification/P2NSRSFixedPivotRangeProjection20260925.lean`

The strongest existing centre piece with usable continuity APIs is
`normalPivotCell f I`.  It refines the fixed-rank locus and supplies a fixed
finite normal-frame index type, continuous frame vectors, and a positive
derivative Gram matrix.

The new atom proves:

- continuity of every explicit derivative-Gram inverse entry on a live pivot
  cell;
- joint continuity of the Cramer projector
  `V (Vᵀ V)⁻¹ Vᵀ` in the pivot-cell centre and output vector;
- the derivative-image pivot frame spans the literal range of `Df(x)`;
- the explicit Cramer vector has the same inner product against every pivot
  derivative-image vector as the original ambient vector;
- the unconditional identity
  `fixedPivotRangeProjectionValue_eq_derivativeRangeProjection`, proved by
  the uniqueness characterization of orthogonal projection;
- joint continuity of the genuine frozen range projection, with no
  identification premise;
- Borelness of the corresponding fixed-grid projected-compatibility layer.

The former pure linear-algebra premise is closed.  The proof uses the same
literal `f`, pivot cell `I`, point `x`, derivative range, and finite frame.
It introduces no surrogate map, chart, radius, compact bound, or selection.
The compatibility proposition `HasFixedPivotRangeProjectionIdentification`
is retained only as a downstream alias, and is now proved unconditionally by
`hasFixedPivotRangeProjectionIdentification`.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFixedPivotRangeProjection20260925.lean
```

Result: exit code `0`.  All exported proof theorems report only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx`.  No registry or ledger
file was changed by this focused atom.
