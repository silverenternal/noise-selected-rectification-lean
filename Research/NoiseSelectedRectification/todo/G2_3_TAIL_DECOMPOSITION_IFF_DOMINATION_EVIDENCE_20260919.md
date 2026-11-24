# G2-3 exact tail-decomposition criterion (2026-09-19)

`G2_3TailDecompositionIffHeadDomination20260919.lean` proves the exact
minimal criterion: for a finite head measure, a nonnegative measure `tail`
with `tail + head = law` exists if and only if `head ≤ law`.  The forward
direction is measure order under addition; the reverse direction uses the
canonical subtraction `law - head`.

This turns the remaining NSR-S decomposition task into one precise obligation:
prove finite-head domination. No such domination is currently derived from
the allocation API, so G2-3 remains `in_progress`.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3TailDecompositionIffHeadDomination20260919.lean
```
