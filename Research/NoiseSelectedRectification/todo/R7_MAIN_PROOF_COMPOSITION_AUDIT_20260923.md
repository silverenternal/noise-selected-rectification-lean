# R7 main-proof composition audit — 2026-09-23

## Scope and method

This audit rechecks the B1 predecessor named in
`00_05_EXECUTABLE_CONVERGENCE_BACKLOG_20260923.md` against the current tree,
not the obsolete missing-file report from 2026-09-16. The following focused
commands pass:

```text
lake env lean Research/NoiseSelectedRectification/R7LogTailCriticalIntegralComparison.lean
lake env lean Research/NoiseSelectedRectification/R7LogTailSectionBridgeAtom.lean
lake env lean Research/NoiseSelectedRectification/R7MinSetGeometryAtom.lean
lake env lean Research/NoiseSelectedRectification/R7LogLogNormalizerAtom.lean
```

All printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. All four modules are in both `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

## Current composition result

| Ingredient | Current checked statement | Relation to displayed R7 result |
| --- | --- | --- |
| Critical integral comparison | finite/tail integrability and comparison interface | usable local analytic input |
| `R7_total_variation_escape` | sum of an integrable-regime moving-cutoff integral (`beta > 1/2`) and a critical post-root tail tends to its displayed sum | not an R7 posterior TV theorem; its own source excludes a critical-`beta` head-plus-tail composition |
| Minimum-set atom | `univ × {0}`, closed and noncompact | geometry witness only; no limiting law |
| Log-log normalizer atom | exact `log 4` remainder constant and post-root tail vanishing | explicitly leaves the small-noise prefactor and critical head asymptotic open |
| Physical tagged-coordinate chain | exact posterior pushforward to the normalized tagged target and uniform diagonal restriction error | a coordinate law, but not an `L¹` physical-density TV interface |

## Verdict

**B1 is partially closed at the atomic level and blocked at the final
composition edge.** No theorem in the current registered chain composes the
critical head normalizer asymptotic, its missing prefactor, and a common
reference-measure `L¹` identification into the displayed manuscript theorem.
The existing atoms themselves state those exclusions. Thus neither a full
posterior-TV result nor submission readiness follows from their compilation.

## Smallest admissible next theorem

The next R7 theorem must either prove the explicit critical head normalizer
asymptotic including its prefactor, or prove the common-reference-measure
`L¹` transport required by
`R7PhysicalCoordinateL1MapTransport20260923.tendsto_physicalDensityTV_zero_of_coordinate_map`.
It must name the source posterior and candidate density, rather than accept
that `L¹` estimate as a hypothesis. A proof of only a further tail bound does
not close this edge.
