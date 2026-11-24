# G2-3 sequence BL observable reassembly (2026-09-19)

`G2_3SequenceBLObservableReassembly20260919.lean` proves
`tendsto_observable_difference_of_tail_decomposition`. Given exact sequence
decompositions `law n = head n + tail n`, explicit integrability of a fixed
unit bounded-Lipschitz test (and its norm and the constant one against the
tail) gives

```text
|∫ test d(law n) - ∫ test d(head n)| ≤ (tail n).real univ.
```

Thus tail masses tending to zero along `atTop` imply observable discrepancy
tending to zero. The proof uses `integral_add_measure`, the unit bound,
`norm_integral_le_integral_norm`, and order squeeze; `#print axioms` reports
only Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

This is conditional: it does not construct the decomposition for NSR-S, prove
finite-head domination, or identify a geometric tail with `tail`; G2-3 stays
`in_progress`.

Verification: `lake env lean G2_3SequenceBLObservableReassembly20260919.lean`
passed on 2026-09-19.
