# G2-3 conditional BL reassembly from a tail measure (2026-09-19)

`G2_3ConditionalBLFromTailMeasure20260919.lean` is the composition endpoint
for the new observable interface.  Given the existing finite weighted-head
identities and component BL limits, an eventual measure decomposition
`law = head + tailMeasure`, explicit test integrability, and

```text
(tailMeasure epsilon).real univ → 0,
```

the theorem proves full bounded-Lipschitz convergence.  Observable domination
is generated internally by the unit-BL bound and
`eventually_observable_mass_bound_of_tailMeasure_decomposition`.

This is conditional: the current NSR-S allocation does not yet construct the
required tail measure decomposition or verify all integrability premises.
Thus it supplies a reusable G2-3 interface but does not promote G2-3 to
passed.

Validation:

```text
lake build Research.NoiseSelectedRectification.G2_3ConditionalBLFromTailMeasure20260919
lake env lean Research/NoiseSelectedRectification/G2_3ConditionalBLFromTailMeasure20260919.lean
```

Final integrated replay: FlowA 9506 jobs; trusted boundary 12650 declarations;
coverage 372 cited / 856 closure; missing and uncovered both zero. The theorem
remains conditional on the actual tail-measure decomposition.
