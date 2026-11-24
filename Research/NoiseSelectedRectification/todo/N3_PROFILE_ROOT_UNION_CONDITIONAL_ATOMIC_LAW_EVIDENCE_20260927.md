# Profile-class conditional root-union atomic law (2026-09-27)

**State: passed for the literal physical root-box union.**

`N3ProfileRootUnionConditionalAtomicLaw20260927.lean` chooses one common
physical root-box radius for a `PeriodicSimpleRootProfile` and proves that the
true Gaussian posterior conditioned on the union of those boxes converges, for
every unit bounded-Lipschitz physical test, to the normalized countable atomic
mixture at the periodic roots.  The limiting weights are strictly positive
and their sum is one.

The proof combines weighted fixed-cell DCT, exact physical COV, a common
Gaussian majorant, countable dominated limit exchange, exact disjoint root-box
reassembly, and the positive denominator quotient.  It concerns the literal
physical union and does not identify it with the original canonical
`Classical.choose` allocation, does not assert ambient total-variation
convergence to atoms, and does not provide an unconditional full-plane atomic
law.

Verification: focused Lean compilation passes; the final declarations report
only `propext`, `Classical.choice`, and `Quot.sound`.

