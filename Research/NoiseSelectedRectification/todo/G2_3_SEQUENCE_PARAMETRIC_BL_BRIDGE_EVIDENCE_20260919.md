# G2-3 sequence-to-parametric BL bridge evidence (2026-09-19)

`G2_3SequenceParametricBLBridge20260919.lean` registers
`boundedLipschitzConverges_of_sequence_index_tendsto_atTop`.

Given a finite-metric Borel state space, a limiting measure `limitLaw`, and a
sequence `head : ℕ → Measure X` whose integrals converge against every unit
bounded-Lipschitz test (the `SequenceBoundedLipschitzConverges` predicate),
the theorem allows any parameterized truncation index
`index : ℝ → ℕ` satisfying `Tendsto index (𝓝[>] 0) atTop`.  It proves
`BoundedLipschitzConverges (fun ε => head (index ε)) limitLaw`.
The proof is kernel checked by composing the sequence difference limit with
`hindex`, then subtracting from the constant limiting integral.  It does not
assert that an NSR-S parameter has such an index, nor identify abstract
`head` measures with NSR-S heads.

## Verification

```text
lake build Research.NoiseSelectedRectification.G2_3SequenceParametricBLBridge20260919
```

The focused build succeeded.  The declaration reports only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is present.
The new module is listed in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.
