# Affine C1-aligned determinant-bound evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1AlignedDeterminantBound20260924.lean`

## Claims checked

* compactness of the closed affine coordinate square;
* strict containment of the closed half-radius square in the old open cell;
* same-allocation half-radius C1-aligned refinement;
* continuity of the exact selected-inverse absolute determinant on the
  compact envelope;
* incidence of every exact product preimage with that envelope;
* existence and finiteness of the resulting `ENNReal` determinant bound.

## Focused replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1AlignedDeterminantBound20260924.lean
```

Result: passed on 2026-09-24.

All three printed declarations use only:

```text
propext
Classical.choice
Quot.sound
```

The source contains no `sorry`, `admit`, or `sorryAx`.  The theorem does not
assert the unsupported stronger claim that every arbitrary unshrunk open C1
cell already has a uniform determinant bound.
