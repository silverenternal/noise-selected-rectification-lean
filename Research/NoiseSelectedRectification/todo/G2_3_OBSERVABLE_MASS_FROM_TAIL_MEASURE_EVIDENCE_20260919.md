# G2-3 observable domination from a tail-measure decomposition (2026-09-19)

`G2_3ObservableMassFromTailMeasure20260919.lean` supplies the minimal
conditional positive bridge missing from scalar tail-mass arguments.  If the
full measure is eventually `head + tailMeasure`, and the displayed test,
its norm, and the constant-one function are integrable on the relevant
pieces, then every unit-BL observable satisfies

```text
|∫ test d law - ∫ test d head| ≤ (tailMeasure).real univ.
```

The proof uses `integral_add_measure`, the unit bound on the test, and
`norm_integral_le_integral_norm`; all integrability hypotheses are explicit.
This output can be fed directly into the existing finite-head/tail BL
reassembly theorem.  It does not claim that NSR-S physical tails currently
provide such a measure decomposition.

Validation:

```text
lake build Research.NoiseSelectedRectification.G2_3ObservableMassFromTailMeasure20260919
lake env lean Research/NoiseSelectedRectification/G2_3ObservableMassFromTailMeasure20260919.lean
```

The module is registered in `lakefile.lean` and the trusted boundary.

Final integrated replay: FlowA 9504 jobs; trusted boundary 12647 declarations;
coverage 370 cited / 854 closure; missing and uncovered both zero. The theorem
remains conditional because NSR-S has not supplied the eventual tail-measure
decomposition.
