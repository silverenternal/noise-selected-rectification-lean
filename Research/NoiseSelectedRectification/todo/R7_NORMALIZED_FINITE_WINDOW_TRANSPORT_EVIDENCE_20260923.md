# R7-COV-5a: normalized finite normal-window transport

**Status:** proved in the focused, unregistered Lean atom
`R7NormalizedFiniteWindowTransport20260923.lean`.

## Exact checked statements

Let `Z(L,beta) = scalarPhysicalIteratedNormalizer L beta` and
`c(L,beta) = (ENNReal.ofReal Z(L,beta))⁻¹`. The atom proves:

1. `scalarPhysicalPosteriorMeasure L beta = c(L,beta) • scalarPhysicalRawMeasure L beta`;
2. `scalarPhysicalPosteriorMeasure L beta univ = 1`;
3. for every Borel normal window `J`, the certified raw normal-skew map
   transports the normalized restriction to the same scalar multiple of the
   literal target bind;
4. the target is also expressed as product Lebesgue measure with density
   `r7TargetJointDensity L beta J`.

```lean
Measure.map (r7NormalSkewMap L beta)
  ((scalarPhysicalPosteriorMeasure L beta).restrict
    (r7SourceNormalWindow L beta J)) =
  r7PhysicalNormalizerInv L beta •
    ((volume.prod volume).withDensity (r7TargetJointDensity L beta J))
```

## Proof basis

The proof composes the proved global normalizer identity and positivity with
the raw finite-window skew COV, `Measure.restrict_smul`, `Measure.map_smul`,
and `withDensity_smul`. It has no assumptions and no `sorry`.

## Boundary retained

This is a normalized **finite normal-window** transport. It does not identify
the full square/sign coordinate pushforward, reassemble finite square branches
into a global coordinate law, pass normal-window exhaustion through the target
map, or prove a TV assertion.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7NormalizedFiniteWindowTransport20260923.lean
```

passed on 2026-09-23. `#print axioms` lists only `propext`,
`Classical.choice`, and `Quot.sound` for all four theorems.

The module is registered. Full replay passed at 9,690 jobs; trusted boundary
checked 13,524 declarations; coverage was 531 cited / 1,040 local / 0 missing
/ 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_normalized_annulus.json` SHA-256:
`67febcc8eab9a7b38734e002e1edc764432be5147c02b86adb6522cc9a3ee08b`.
