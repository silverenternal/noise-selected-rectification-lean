# G4 operator closure atom evidence (2026-09-13)

`G4OperatorClosureAtom.lean` compiles with:

```text
lake env lean Research/NoiseSelectedRectification/G4OperatorClosureAtom.lean
```

Output:

```text
'VPSP.HermiteHodgeSpectrum.modeAmplitude_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

The checked theorem is the exponential semigroup identity
`modeAmplitude n (τ + σ) = modeAmplitude n τ * modeAmplitude n σ`.
It is an algebraic closure property of the candidate scalar mode only. It does
not establish global OU law, posterior velocity closure, RLF regularity,
zero-refresh limits, weak PDE identification, or Brenier/operator closure for
NSR-S. G4 remains blocked.
