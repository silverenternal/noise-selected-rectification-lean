# G2-3 disjoint exhaustion to tail vanishing (2026-09-19)

## Status

`passed` as a kernel-checked measure-level composition atom; G2-3 itself
remains `in_progress`.

## Checked statement

`G2_3DisjointExhaustionTailVanishing20260919.lean` proves that, for a finite
law, a countable pairwise-disjoint measurable family whose union has the full
law mass yields finite initial-union restricted heads with mass tending to one.
Since each restricted head is automatically dominated by the law, the
canonical remainder `law - head` has total mass tending to zero.  The proof
composes monotone continuity of measure with the previously checked
head-mass-to-tail theorem.

This does not identify NSR-S allocation pieces, nor prove their measurability,
pairwise disjointness, or exhaustion.  Those remain explicit upstream
obligations.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G2_3DisjointExhaustionTailVanishing20260919.lean
```

The declaration reports only the standard kernel axioms (`propext`, choice,
quotient soundness); no `sorryAx` is used.
