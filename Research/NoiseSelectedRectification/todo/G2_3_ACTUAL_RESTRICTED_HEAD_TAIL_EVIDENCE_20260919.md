# G2-3 actual restricted-head tail evidence (2026-09-19)

`G2_3ActualRestrictedHeadTail20260919.lean` provides a kernel-checked
measure-theoretic realization when the finite head is the restriction of the
full law to a measurable selected region `A`: automatic domination,
complement reassembly, exact tail identification, and (for a finite law) the
total-mass subtraction identity.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/G2_3ActualRestrictedHeadTail20260919.lean
```

This does not identify a general NSR-S finite head with a literal restriction;
that geometric/source identification remains open.
