# G4 OU boundary-layer build/axiom audit

Command from the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/OUPosteriorBoundaryLayer.lean
```

Exit status is 0. The module checks the variance identity, off-diagonal
little-o estimate and obstruction, exact boundary-layer kernel, common scale
cancellation, and inverse-gap quotient. Every printed declaration uses only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

This evidence supports the endpoint algebra listed in `todo/G3_G4_evidence_20260912.md` and
`todo/05_execution_ledger.md`. It does not close G4: the zero-refresh quotient
still lacks a globally defined state-space law and the required weak/source
limit estimates.
