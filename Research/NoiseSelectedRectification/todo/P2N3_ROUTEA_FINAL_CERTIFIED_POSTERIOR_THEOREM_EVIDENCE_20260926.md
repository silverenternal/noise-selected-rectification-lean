# Route-A conditional final certified-posterior theorem (2026-09-26)

## Artifact

`P2N3RouteAFinalCertifiedPosteriorTheorem20260926.lean`, theorem
`VPSP.P2N3RouteAFinalCertifiedPosteriorTheorem20260926.routeA_conditional_final_certified_posterior`.

## Statement

The theorem is a named conditional Route-A conjunction.  It
assumes, explicitly:

- measurable-embedding source-to-physical maps `f i` indexed by `i : ℕ`;
- one common target certificate `ν a i ≤ C • Measure.map (f i) μ` with finite `C`;
- measurable allocated source sets `E a i ⊆ cell i`;
- one finite source `majorant` budget over the cells;
- three measurable target observables whose pullbacks are a.e. bounded by that
  majorant;
- fixed-cell bounded-Lipschitz observable limits and one common finite-head
  comparison tail for the genuine law and the named limit law.

It concludes simultaneously that one finite index head controls, uniformly in
`a`, the sum of the three physical target tails on the literal embedded images
and that `BoundedLipschitzConverges law limitLaw` holds.

## Proof composition

The finite physical head is obtained from
`N2N3RouteACommonMajorant20260926.exists_finset_uniform_physical_triple_tail_lt_of_common_majorant`.
The BL endpoint is obtained from
`P2N3CommonCellObservableBLAssembly20260926.boundedLipschitzConverges_of_common_cell_observable_tail`.
The theorem exposes two independent caller contracts in one declaration. The
physical head is **not consumed** by the BL proof: the latter uses the separate
`htail` premise. See `todo/ROUTE_A_FINAL_THEOREM_DEPENDENCY_AUDIT_20260926.md`
for the hypothesis-consumption table. The actual physical-tail-to-posterior
comparison remains an open bridge.

## Scope boundary

This is a conditional Route-A candidate.  It does not prove that F-side NSR
geometry produces the embeddings, physical domination certificate, common
majorant, fixed-cell limits, or reassembly tail.  It does not identify
Hausdorff/coarea measure, and it does not promote the generic N1/N2/N3 blocked
interfaces or N6.  The preceding JMAA-stage manuscript remains archival.

## Verification

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/P2N3RouteAFinalCertifiedPosteriorTheorem20260926.lean
```

Full command:

```text
lake build
```

The focused theorem and full project build pass.  The theorem's trusted
axioms are only `propext`, `Classical.choice`, and `Quot.sound`; it introduces
no `sorryAx`.
