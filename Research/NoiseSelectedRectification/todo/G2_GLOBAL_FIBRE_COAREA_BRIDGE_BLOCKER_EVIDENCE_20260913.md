# G2-1 Global fibre-measure/coarea bridge evidence (2026-09-13)

Status: **blocked (precise research obligation; local components available)**.

The existing files were replayed and checked. `P2NSRSLocalCOVCell` closes local
measurable embedding, image measurability, and square COV. The frozen-gram
interface closes a countable disjoint labelled zero-fibre decomposition.
`P2LocalMeasureComparison.measure_le_smul_of_countable_measurable_cover` can
sum a *single* reference measure under a uniform cellwise comparison.

That theorem cannot be instantiated for NSR-S: each cell requires a different
Hausdorff stratum measure, while no global coarea/disintegration measure is
defined; the nonlinear inverse/tangent Hausdorff coefficient has not yet been
identified with the reciprocal of the derivative-defined `normalGram`; and
no energy/ownership estimate charges off-fibre near-level mass to the intrinsic
slice budget. Consequently the local atoms do not imply the global
`G_q` transfer. This is a geometric blocker, not an analytic scalar-limit
blocker. No `sorry`, user axiom, or unverified literature theorem is used.

Replay commands and source references:

```text
lake env lean P2NSRSLocalCOVCell.lean
lake env lean P2NSRSNearLevelFrozenGramInterface.lean
lake env lean P2LocalMeasureComparison.lean
```

All replayed declarations remain within the trusted foundational boundary.

Current refinement after the full-rectangle batch: `normalGram` is already
defined from the actual derivative normal restriction. Its continuity and
reciprocal continuity across pivots on every fixed-rank locus, including an
F-derived owned inverse slice, are proved. Full-normal and compact-tangent
physical rectangle asymptotics also pass. These remove the former local
continuity/integration gaps but do not identify the nonlinear Hausdorff
coefficient or supply a global physical charge estimate. A charge estimate
cannot simply use each cell's own zero slice: the empty-slice obstruction
must be addressed by justified projection/redistribution and overlap control.
See `todo/G2_COUNTABLE_TAIL_AND_PHYSICAL_SCALING_REVIEW_20260913.md`.
