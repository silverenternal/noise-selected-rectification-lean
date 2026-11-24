# N1 conditional live selected mass sandwich blueprint (2026-09-24)

## Exact conditional bridge

Assume the literal
`HasAffineAlignedMeasurableSubsetCOV P prior epsilon`. Its `univ` member says
that the same corrected explicit cell measure and live selected cell measure
have equal total mass. The registered corrected/aligned measure equality and
`withDensity_apply` identify that total with the aligned physical set integral.

## Composition

Compose this equality with the compact correction theorem:

```text
m * translatedRawCellMass
  <= liveSelectedCellMeasure univ
  <= M * translatedRawCellMass.
```

The lower constant is already positive. Replace the finite upper witness by
`M+m` so both packaged NNReal constants are strictly positive.

## Countable-tail boundary

This is a one-cell result. For pair-indexed cells it would only give

```text
liveMass_i <= M_i * rawMass_i.
```

Even if every `M_i` is finite, summability of `rawMass_i` does not imply
summability or tail decay of `M_i * rawMass_i`. A global pair-tail theorem
therefore still requires either:

1. a uniform finite bound `sup_i M_i < infinity`; or
2. the weighted budget `Summable (fun i => M_i * rawMass_i)` with its tails;
3. a stronger cell-dependent domination by an already summable intrinsic
   majorant.

No one of these follows from compactness applied separately to each cell.
