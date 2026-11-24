# G3-2 inverse-square envelope obstruction (2026-09-18)

`P3InverseSquareEnvelopeObstruction20260918.lean` formalizes the exact scaling gap in the finite-noise energy estimate.  Writing

```text
energyEnvelope A ε = A / (2 ε^2),
```

its theorem `no_uniform_real_bound_of_positive_A` proves, for every `A > 0`,
that no finite real `b` can satisfy
`energyEnvelope A ((n+1)⁻¹) ≤ b` for every natural `n`.  The proof is an
explicit Archimedean contradiction: choose `n > 2b/A`; then the envelope is
at least `A n/2 > b`.

This is a scalar pointwise obstruction, independent of allocation geometry. It
shows that the available finite-noise estimate `A/(2 ε²)` cannot itself be the
noise-independent integrable majorant required by the conditional DCT bridge
in `P3NoiseUniformWeakSourceLimit.lean`. A successful G3-2 proof must instead
supply a compensating ε-dependent source factor, rescaling, or a different
uniform-integral argument. The companion theorem `quadratic_compensation_eq` proves the exact conditional
repair: multiplying by an `ε²` source factor gives the uniform value `C*A/2`
for every nonzero ε.  NSR-S does not currently provide this compensation.
The obstruction theorem does not claim that the actual normalized NSR-S source
diverges; it only rules out this direct majorant route.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/P3InverseSquareEnvelopeObstruction20260918.lean
lake build FlowAArchitectureProofs
```

Both pass; the theorem has only Lean's standard classical/propositional
axioms (`propext`, `Classical.choice`, `Quot.sound`). G3-2 remains `blocked`.
