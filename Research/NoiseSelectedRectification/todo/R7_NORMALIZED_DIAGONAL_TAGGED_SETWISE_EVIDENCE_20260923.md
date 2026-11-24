# R7 normalized diagonal tagged setwise evidence — 2026-09-23

## Scope

`R7NormalizedDiagonalTaggedSetwise20260923.lean` scales the concrete diagonal
normal/square tagged target restrictions from `R7DiagonalDoubleExhaustion20260923`
by the already verified global physical normalizer reciprocal.

## Checked statements

- `tendsto_r7NormalizedDiagonalTaggedMeasure_apply`: for every Borel tagged
  event, the normalized diagonal measures converge to the normalized full
  tagged target measure.
- `r7NormalizedFullTaggedTargetMeasure_univ`: the full normalized tagged
  target measure has total mass exactly one.  This is obtained by the raw
  tagged/full-target mass identity and the separately verified ambient
  posterior normalization theorem.
- `tendsto_r7NormalizedDiagonalTaggedMeasure_univ`: normalized diagonal total
  masses converge to one.

The atom proves setwise convergence only.  It does not assert total variation
convergence or add an identification beyond the concrete full tagged target
measure already defined in the raw exhaustion atom.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7NormalizedDiagonalTaggedSetwise20260923.lean
```

passed on 2026-09-23.  Its three exported theorems print only Lean's standard
logical axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx` is
reported.
