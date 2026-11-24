# G2-3 tail measure from head domination (2026-09-19)

`G2_3TailMeasureFromHeadDomination20260919.lean` identifies a concrete
minimal route to the missing decomposition.  At one parameter value, if the
finite head measure satisfies `head ≤ law`, then the canonical subtraction
`tail = law - head` is a genuine measure and

```text
tail + head = law.
```

Thus an NSR-S proof of finite-head domination would construct the tail measure
needed by the minimal BL reassembly interface.  The project currently does
not establish this domination for its physical/head allocation, so this is a
conditional bridge rather than a G2-3 closure.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3TailMeasureFromHeadDomination20260919.lean
```
