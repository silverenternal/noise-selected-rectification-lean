# G1-2 compact ambient residual-gap route instantiation audit (2026-09-14)

Status: **not instantiated; conditional compact route remains blocked on
three named hypotheses.** This is an interface audit, not a failure of the
conditional theorem and not a G1-2 completion claim.

## Conditional bridge available

`P2NSRSCompactAmbientResidualGap.lean` proves that a finite ambient head `H`
has a positive residual-near inclusion in a rectangle union `R` if there is a
compact `C` satisfying:

```text
H subset C,
zeroFibre intersect C subset interior(R),
Continuous residual.
```

The last item is available from the project regularity assumptions. The first
two are not outputs of the finite-head APIs below.

## Current API comparison

| available theorem | actual conclusion | missing compact-route hypothesis |
| --- | --- | --- |
| `exists_budget_selected_finite_stratum_cores_and_source_head` in `P2NSRSIntrinsicGqBudgetHead.lean` | Each selected `K alpha` is a compact literal-stratum subset and lies in a finite **open** `canonicalSourceHeadRegion`. | It does not bound that open source head, give a compact ambient `C`, or cover all of the allocated head. |
| `exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core` in `P2ActualPhysicalRectangleCoreCover.lean` | A finite rectangle family covers an individual compact stratum core. | It gives `K subset R`; it does not give `zeroFibre intersect C subset interior(R)` for an ambient compact container. |
| `nearLevelAllocatedSourceHead` in `P2NSRSFiniteSourceHeadRefinement.lean` | The physical head is the near-level allocation intersected with the finite open source-head region. | It is a Borel ambient head, with no compact containment or equality to the selected zero-fibre cores. |

The exact finite-head zero-slice identity in
`P2NSRSNearLevelFrozenGramInterface.lean` identifies the head's zero slice;
it does not show that this slice is the compact-core union. Thus it cannot
supply the missing interior cover.

## Disposition

The compact route is a valid future completion route only after a new theorem
provides both a compact ambient localization of the exact allocated head and
an interior rectangle cover of every zero-fibre point in that localization.
Replacing those requirements by `K subset R`, source openness, Borelness, or
the intrinsic `G_q` tail is invalid: these statements control different sets
or only zero-fibre mass.

G1-2 remains `in_progress`; its earliest unmet mathematical predecessor is
still an ambient-to-section redistribution/coarea or an equivalent compact
localization-plus-interior-cover theorem. G2-2 remains `in_progress` because
no physical charge/tail implication follows here.

## Replays inspected

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSIntrinsicGqBudgetHead.lean
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalRectangleCoreCover.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelFrozenGramInterface.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCompactAmbientResidualGap.lean
```

All four commands exited zero on 2026-09-14. The current full trusted-boundary
replay is recorded as checking 11178 VPSP declarations.
