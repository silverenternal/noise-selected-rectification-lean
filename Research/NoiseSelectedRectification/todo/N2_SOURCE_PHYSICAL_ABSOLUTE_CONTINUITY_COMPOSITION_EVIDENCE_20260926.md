# N2 source/physical absolute-continuity composition — evidence (2026-09-26)

`N2SourcePhysicalAbsoluteContinuityComposition20260926.lean` supplies three
kernel-checked consumers of the N2 nullity gate:

* `absolutelyContinuous_transitive` composes physical `≪` source through an
  intermediate chart/reference measure;
* `ae_eq_transfer_of_absolutelyContinuous` transports a source-a.e. identity
  to physical-a.e. under that certificate;
* `absolutelyContinuous_countable_iUnion_null` transports a countable union of
  source-null exceptional sets to a physical-null union.

These are measure-theoretic middleware only. They do not establish the
absolute-continuity certificate for the NSR allocation, nor any chart,
Hausdorff/coarea, Jacobian, epsilon-dependent domination, or posterior result.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2SourcePhysicalAbsoluteContinuityComposition20260926.lean
```

passes. The declarations use only `propext`, `Classical.choice`, and
`Quot.sound` in the trusted-boundary report.
