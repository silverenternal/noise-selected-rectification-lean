# R7 critical Beta half-one atom

`R7CriticalBetaHalfOneAtom.lean` kernel-checks the exact complex Beta value
`Complex.betaIntegral (1/2) 1 = 2` and its real part. This isolates the
Beta factor contributing the scalar critical prefactor. It does not by itself
prove the full `2*sqrt(pi)` normalizer prefactor, the Mellin asymptotic, a
matrix/nonlinear extension, probability, TV, novelty, or submission status.

Validation: `lake env lean Research/NoiseSelectedRectification/R7CriticalBetaHalfOneAtom.lean`;
axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
