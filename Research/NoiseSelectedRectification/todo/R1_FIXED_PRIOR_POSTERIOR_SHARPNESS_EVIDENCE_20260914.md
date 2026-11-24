# R1-S fixed-prior posterior sharpness evidence

`R1FixedPriorPosteriorSharpness.lean` adds a checked measure-level bridge to
the existing fixed atomic-prior construction.

It defines the actual unnormalised evidence
`rawEvidence n = integral likelihood_(epsilon_n) d priorNumerator` and proves
`selectedMass_le_rawEvidence`: the selected Dirac summand is a submeasure of
the real prior numerator, and its Bochner integral is exactly
`selectedMass n`.  Hence `rawEvidence_pos` is established without assuming a
normalizer.

The module also proves that finite-prior normalization cancels from a
likelihood quotient, and proves the following conditional completion bridge:
when this actual raw evidence is bounded by
`selectedMass n + competingMassUpper n`, the selected singleton posterior
mass converges to one.  The lower envelope is exact and its error is the
already checked
`3 exp(-s_n/4) + 2 exp(-5 s_n/4) -> 0`.  A separate theorem puts the selected
atom outside `M * epsilon_n` for every fixed `M` eventually.

The one remaining premise is not concealed: Lean has not yet split the
infinite raw evidence into baseline, earlier atoms, selected atom, and later
atoms to prove the displayed upper bound.  Thus this file does **not** claim
a completed actual posterior counterexample.  The prior remains fixed and
noise-independent but atomic, and is outside `GaussianPriorCompatibility`.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/R1FixedPriorPosteriorSharpness.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/R1FixedPriorPosteriorSharpness.olean
```

The command exits `0`.  Every printed theorem has only `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
