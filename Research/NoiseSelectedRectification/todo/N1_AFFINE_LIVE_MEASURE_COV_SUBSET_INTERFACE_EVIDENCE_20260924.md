# N1 live measure-COV subset interface evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/N1AffineLiveMeasureCOVSubsetInterface20260924.lean`

## Verified declarations

- `HasAffineAlignedMeasurableSubsetCOV`;
- `hasAffineAlignedMeasurableSubsetCOV_iff_map_eq`;
- `map_affineNormalize_correctedExplicit_eq_normalized_liveSelected_of_subsetCOV`;
- `HasAffineAlignedMeasurableSubsetCOV.total_mass`.

## Evidence classification

The source audit shows the registered aligned theorem concludes an `ENNReal`
whole-cell equality, while the blocker is a target-space `Measure` equality.
The new interface is measure-extension exact: it is equivalent to the blocker
by `Measure.map_apply` and `Measure.ext`, conditional only on measurability of
the same literal selected map.

Root focused Lean replay passed for all three printed endpoints.  Their axiom
dependencies were exactly:

```text
propext
Classical.choice
Quot.sound
```

At that checkpoint the status was `focused passed; pending registration and
full replay`; the registered status is recorded below.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  The trusted boundary checked
16,487 VPSP declarations; status is `passed_scoped; registered`.
