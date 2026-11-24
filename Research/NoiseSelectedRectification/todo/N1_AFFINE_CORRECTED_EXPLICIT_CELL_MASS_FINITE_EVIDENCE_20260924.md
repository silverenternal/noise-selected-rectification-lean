# Evidence: corrected explicit aligned-cell mass finiteness

Implementation:

`Research/NoiseSelectedRectification/N1AffineCorrectedExplicitCellMassFiniteness20260924.lean`

Endpoints:

1. finite same-cell aligned physical lintegral;
2. finite aligned physical measure total mass;
3. finite corrected explicit measure total mass;
4. `IsFiniteMeasure` packaging.

No `sorry`, `axiom`, or `admit` is present.

Root's serialized focused replay passed:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCorrectedExplicitCellMassFiniteness20260924.lean
```

The three printed endpoints use only:

```text
propext
Classical.choice
Quot.sound
```

Focused status: **passed**. Registration, full build and transitive
trusted-boundary replay remain root-owned serial steps.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
