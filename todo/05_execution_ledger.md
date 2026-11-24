
## 2026-09-26 — N2 measurable-embedding image-measure producer

Added `N2MeasurableEmbeddingImageMeasure20260926.lean`.  A measurable
embedding transports every measurable source-cell measure exactly through its
pushforward image, and therefore sends source-null cells to pushforward-null
images.  This is a genuine generic map-side certificate for the N2 image gate,
with only standard trusted axioms.  It deliberately does not identify the
NSR physical Hausdorff measure with that pushforward or provide a nonlinear
coarea/Jacobian theorem; those remain caller obligations.  Evidence:
`todo/N2_MEASURABLE_EMBEDDING_IMAGE_MEASURE_EVIDENCE_20260926.md`.

## 2026-09-26 — N3 cross-cell observable to real tail adapter

`N3CrossCellObservableToRealTail20260926.lean` closes a genuine interface
between the ENNReal source observable consumer and real-valued ratio/BL
middleware. Under a null promoted gap, finite observable and remainder budgets,
and a finite remainder budget `R n → 0`,
`tendsto_toReal_compl_cell_observable_zero_of_null_gap` proves that the
`ENNReal.toReal` selected-cell complement observable tends to zero. The proof
uses the preceding gap-plus-cross-cell estimate, ENNReal finite multiplication,
and squeeze at zero. It does not provide physical image identification,
Hausdorff/coarea transport, or the physical cross-cell estimate; those remain
explicit callers in the blocked N3 interfaces. Focused Lean, lake registration,
and trusted-boundary replay passed (only `propext`, `Classical.choice`, and
`Quot.sound`).

## 2026-09-26 — N2 embedding absolute-continuity image-null adapter

Added `N2PhysicalImageNullFromEmbeddingAC20260926.lean`.  Under an explicit
`ν ≪ Measure.map f μ` certificate and a measurable embedding, source-null
measurable cells have target-null literal images; a restricted cell version
handles `s ⊆ cell`.  This is a genuine map-side physical-null adapter only.
It does not identify Hausdorff/coarea measure or provide NSR transport.
Evidence: `todo/N2_PHYSICAL_IMAGE_NULL_FROM_EMBEDDING_AC_EVIDENCE_20260926.md`.

## 2026-09-26 — Route-A certified-cell transport/ratio composition

Added `N2N3CertifiedCellTransportRatio20260926.lean`.  This composes the
measurable-embedding physical image integral domination certificate with the
one-cell finite-head/cemetery ratio limit.  It gives a complete certified-cell
interface under explicit target-measure domination and explicit cell/cemetery
limits.  The result is conditional Route A only: it does not identify
Hausdorff/coarea measure, prove generic NSR physical transport, or close N6.
Evidence: `todo/N2N3_CERTIFIED_CELL_TRANSPORT_RATIO_EVIDENCE_20260926.md`.

## 2026-09-26 — Route-A common-majorant allocation bridge

Added `N2N3RouteACommonMajorant20260926.lean`.  Under explicit measurable-embedding image domination `ν a i ≤ C • map (f i) μ`, one finite source majorant budget, and three measurable pullback envelopes, the theorem produces one parameter-uniform finite head controlling the sum of three physical target tails.  This is the common-majorant allocation bridge for Route A; it retains all transport and caller hypotheses and does not identify Hausdorff/coarea measure or close generic N6. Evidence: `todo/N2N3_ROUTEA_COMMON_MAJORANT_EVIDENCE_20260926.md`.
