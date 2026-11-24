# G2-3 minimal finite-tail observable interface (2026-09-19)

`G2_3MinimalFiniteTailObservableInterface20260919.lean` removes redundant
tail-side integrability premises from the general observable domination
theorem.  For a fixed unit-BL test, it assumes only:

1. eventual `law = head + tail`;
2. eventual finiteness of `tail univ`; and
3. eventual test integrability under law and head.

Finite-tail bounded-observable integrability is derived internally, yielding
the required discrepancy bound by `(tail).real univ`.  The theorem makes the
minimal analytic contract explicit; proving this contract for the NSR-S
physical tail remains a separate task.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_3MinimalFiniteTailObservableInterface20260919.lean
```
