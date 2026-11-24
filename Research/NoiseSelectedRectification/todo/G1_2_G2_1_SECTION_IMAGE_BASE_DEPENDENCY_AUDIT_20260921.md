# G1-2/G2-1 section, image, and base dependency audit (2026-09-21)

**Disposition:** independent, focused audit.  It adds no theorem, changes no
parent status, and records the exact boundary of the registered interfaces.
`G1-2` and `G2-1` remain `in_progress`.

## Verified local interfaces

| Property | Focused Lean evidence | What is proved | Still an explicit hypothesis or absent bridge |
| --- | --- | --- | --- |
| Allocation indexing | `G1_2MeasurableAllocationOwnerIndex20260918.measurable_allocationOwnerIndex` and `allocationOwnerIndex_eq_iff_mem` | For Borel `A : ℕ → Set X`, the first-hit index is measurable on `⋃ i, A i`; with pairwise disjointness, its `n`-fibre equals `A n`. | This has codomain `ℕ`, not arbitrary stratum labels, and supplies no physical-base section or slice image. |
| Measurable graph pullback | `G1_2MeasurablePhysicalSectionPullback20260918.measurableSet_graphPullback_of_measurable` | A Borel ambient product set pulls back to a Borel set along an already measurable graph `y ↦ (sectionMap y,y)`. | Measurability of `sectionMap` is an input; no NSR-S graph/section is constructed. |
| Countable gluing | `G1_2CountableMeasurableSectionGluing20260921.measurable_gluedSection` and `gluedSection_satisfies_of_local` | Given `localSection n : allocationUnion A → T`, each measurable on the **whole allocated union**, their first-hit composite is measurable.  Under pairwise disjointness and a graph relation assumed for points of `A n`, the composite satisfies that relation. | The module neither creates local sections nor proves measurable extensions from maps defined only on individual cells.  It identifies no physical base or image. |
| Fixed-window image realization | `G1_2AllocatedPhysicalBaseWindowImage20260918.canonicalOwnedPhysicalBase_eq_actual_image_pullback_of_window_subset` | For the promoted rectangle piece, its canonical base is the literal zero-fibre restriction; with an explicit containment in one actual fixed-window image, it is exactly a restricted actual-slice image. | The fixed-window image-containment certificate is assumed.  `exact_window_pullback_implies_window_image_subset` proves that it is necessary for this realization form. |
| Directional local physical-base equality | `G2_1DirectionalOwnerWindowAreaBridge20260918.exists_allocatedZeroFibreRestriction_eq_actualZeroSlice_image_of_directional_witnesses` | A local area radius exists, and for a measurable tangent cell in that radius the two directional inclusions yield `allocatedPiece ∩ zeroFibre = actualZeroSlice '' cell`; the image-to-fibre inclusion is derived locally. | Both owner-cell and normal-window inclusions are assumed.  The result concerns only the zero-fibre restriction, never the full ambient allocated piece. |
| Conditional local pullback and area | `G1_2FixedSourceZeroFibreAreaAtom20260919.exists_fixed_source_zero_fibre_pullback_and_owned_area` | Under Borel, zero-fibre, tangent-image, fixed-chart target, chart-agreement, and window-containment certificates, it proves measurable pullback, exact re-image, `canonicalOwnedPhysicalBase data B = B`, and the local normal-Gram Hausdorff identity. | Those geometry certificates are all premises.  It supplies no allocation-to-window realization or global coarea theorem. |
| Countable area assembly | `G1_2CountableDirectionalAreaAssembly20260919.exists_countable_directional_physicalBase_area_assembly`; `P2NSRSCountableCommonRankZeroFibreAreaAssembly.exists_countable_commonNormalRank_zeroFibre_area_assembly` | Exact `tsum` Hausdorff-area identities for canonical physical bases follow from Borel tangent cells, local-ball bounds, and a per-index zero-fibre-restriction/image equality (or the two directional witnesses). | Generic NSR-S allocation does not derive the per-index image equality/witnesses.  Thus these are conditional assemblies, not a general allocated-cell area formula. |

All focused declarations named above replayed on 2026-09-21, directly or
through their focused import replay.  Their printed closures use only
`propext`, `Classical.choice`, and `Quot.sound`; no focused declaration
reported `sorryAx`.

## Countermodels and their force

* `G1_2MeasurableSectionSelectorCountermodel20260918.measurable_cell_and_owner_do_not_imply_section` gives a two-point, trivial-base-sigma model with a measurable allocated cell and measurable constant owner index, but a nonmeasurable identity selector.  It rules out deriving a physical-base section from cell/index measurability alone.  It is not an NSR-S counterexample.
* `G2_1CountableAssemblyDisjointnessCountermodel20260919.repeatedCell_countable_additivity_fails_without_disjointness` gives repeated Borel `{0}` cells under `dirac 0`: union mass is `1`, while the cell-mass `tsum` is `∞`.  It rules out deriving countable additivity from measurability and cover alone.  It is not an NSR-S counterexample and does not refute a separately proved ownership/disjointness theorem.

## Wording correction

The 2026-09-21 gluing entries in `05_execution_ledger.md` and
`00_05_CURRENT_GATE_RECONCILIATION_20260914.md` had described the input as
“local physical-base sections.”  That could suggest maps defined merely on
individual cells.  The Lean signature instead takes each
`localSection n : allocationUnion A → T` and assumes it measurable on the
entire union.  Both entries now state this extension-level requirement
explicitly.  No other reviewed ledger or reconciliation claim promoted a
conditional image, base, or area statement to a generic NSR-S theorem.
