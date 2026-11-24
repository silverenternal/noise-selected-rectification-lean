# G2-3 tail-mass normalization bridge (2026-09-19)

`G2_3TailMassNormalizationBridge20260919.lean` proves that under finite-head
domination the canonical remainder satisfies

```text
(law - head) univ = law univ - head univ.
```

For a probability law this becomes `1 - head univ`.  Thus once an NSR-S proof
constructs the tail by measure subtraction, vanishing tail mass is exactly a
normalization statement about the finite head.  The theorem is pointwise and
conditional; it does not establish head domination for NSR-S.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3TailMassNormalizationBridge20260919.lean
```
