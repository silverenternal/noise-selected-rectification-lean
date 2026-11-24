# G1-2 alternate full-head / slice-tail route audit (2026-09-14)

Status: **no existing route closes the full near-level allocated head.** This
is an independent replay of the literal `G_q`, Minea, canonical slice-tail,
physical-majorant, and promoted-complement interfaces.  It distinguishes a
valid conditional analytic implication from a geometric premise that has not
been derived.  No G1-2 or G2-2 parent gate is promoted.

## Required target

For the literal, fixed promoted allocation, a usable replacement for finite
physical-rectangle exhaustion must bound the entire allocation-internal tail:

```text
sum_{n >= N} physicalMass(parameter, canonicalAllocatedCell n, epsilon)
  < eta * epsilon^q,
```

with `N` selected before the parameter/noise and with its right side charged
once to the existing literal `G_q` budget.  It may not replace an ambient
allocated cell by its own zero trace when that trace is empty, and it may not
reuse one owner charge for countably many descendants.

## Route classification

| Route | Exact checked declarations / source | Classification | Result and obstruction |
| --- | --- | --- | --- |
| Literal canonical slice charge plus tail transfer | `P2NSRSCanonicalSliceCharge.summable_sliceCharge_toNNReal`; `P2NSRSCanonicalSliceTailTransfer.uniformTail_of_local_canonicalSliceCharge_bound` | **blocked** | The one literal budget gives summable `sliceCharge n`; the second theorem yields the required uniform index tail only from `hlocal_charge : contribution parameter n <= C * sliceCharge n`. No existing theorem derives this inequality for the full ambient cell. |
| Canonical finite-head charge identity | `P2NSRSCanonicalFiniteHeadCharge.intrinsicMeasure_allocatedStratumHead_eq_sum_sliceCharge`; `sum_contribution_le_constant_mul_intrinsicMeasure_allocatedStratumHead` | **blocked** | Exact finite union charge accounting is valid, but it has the same missing same-cell/coarea premise. It neither controls a countable tail nor turns ambient volume into Hausdorff slice mass. |
| Literal stratum budget and compact cores | `P2NSRSIntrinsicGqBudget.exists_finset_closedGridIntrinsicGqStratumMass_tsum_compl_lt`; `exists_budget_selected_finite_stratum_cores_and_source_head` | **feasible only for intrinsic mass selection; blocked as a physical-tail route** | It produces a true literal stratum tail and compact zero-fibre cores, but its output contains no ambient physical mass estimate. The finite source head covers the compact cores, not the full `nearLevelAllocatedSourceHead`; the latter replacement was falsified in `G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md`. |
| Promoted allocation complement suppression | `P2NSRSPromotedComplementTail.residualEvidence_eq_tsum_promotedAllocatedCells_add_complement`; `setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential`; `promotedComplement_posteriorWeight_tendsto_zero_of_evidence_floor` | **feasible, but disjoint from the requested internal-tail problem** | The whole complement of `nearLevelCanonicalAllocatedRegion` has a genuine exponentially small bound under a probability prior. The exact reassembly leaves the entire countable cell tsum inside the allocation untouched. Thus this controls the cemetery, not `sum_{n >= N}` of allocated cells. |
| Conditional allocation budget | `P2NSRSAllocationBudgetBridge.allocatedCell_integral_le_rescaled_intrinsic_budget` | **retired as an immediate completion path** | It requires every allocated cell to lie in a prescribed `smallRadiusSet rho c epsilon` and a literal a.e. bound `g0 <= rho^q * gq`. Current allocation theorems provide neither localization nor this comparison. `G1_2_G2_2_CONDITIONAL_BRIDGE_COMPOSITION_AUDIT_20260914.md` records the failed composition. |
| Fixed physical pointwise majorant | `P2NSRSPhysicalMajorant.Spec`; `P2GaussianPhysicalEnvelopeObstruction.no_physical_spec_cell_near_quadratic_peak` | **retired** | The generic fixed-domain normalized pointwise envelope is false even at a regular quadratic peak. Its valid conditional summation lemmas cannot instantiate the target without a different derived integral/rescaled-coordinate budget. |
| Minea--Paltanea rescaled normal envelope | Primary Theorem 3 transcribed in `G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md`; variable-correct calculation in `G1_2_MINEA_MAJORANT_TRANSLATION_BLUEPRINT_20260913.md` | **blocked for NSR-S; feasible conditional comparator technique** | Given a summable sequence `A_k` bounding each inverse-chart Jacobian on a common normal window, rescaling gives `integral_cell <= epsilon * B * sqrt(pi) * A_k` and a uniform tail. The live literal `G_q` is a Hausdorff integral of an F-derived field; no declaration derives the required `A_k`, common window, allocated ownership, or physical coverage from it. This source cannot be imported as an NSR-S theorem. |
| Product section domination | `P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope` | **feasible conditional atom; blocked at redistribution** | It gives exactly the correct product estimate after a piece has `B subset N x T0`. Current allocation Borelness/Fubini does not construct that section-controlled, exact, single-charge reassembly for the entire ambient head. |
| Local actual physical charge rectangles | `P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`; `P2ActualPhysicalRectangleCoreCover.exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core` | **blocked for full head; valid local result** | These give local slice-charged rectangles and finite compact-core coverage. They do not cover all ambient off-fibre points in a finite source head. The unconditional exhaustion implication is false; a residual gap or an a.e.-null omitted set is an additional premise. |

## Falsification checks

1. **Empty own slice.** `P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice` proves that a positive-volume allocated cell with empty literal allocated zero slice cannot satisfy any estimate by a multiple of its own `sliceCharge`. This rejects the only direct premise that would make the canonical slice-tail theorem applicable to arbitrary cells.

2. **Repeated owner charge.** `P2NSRSPhysicalMajorant.repeated_owner_unit_budget_is_infinite` proves `sum' n, 1 = infinity`; assigning one positive stratum mass to every descendant cell cannot yield a global budget. Any alternative must use a per-child split whose ownerwise sum is bounded, as in `product_budget_tsum_le_owner_tsum`.

3. **Compact core does not exhaust ambient head.** The clean model recorded in `G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md` has `F(u,v)=v`, a compact core inside a local rectangle, and zero-fibre points of the ambient head outside it. Thus local IFT rectangles cannot alone yield a positive residual gap on the omitted head.

## Consequence and next admissible theorem

The only non-retired route that could replace finite-head rectangle exhaustion
is a **global measurable redistribution** of the full near-level allocation
into countably many F-derived product pieces, together with:

```text
B_(owner,j) subset normalWindow_owner x tangentBase_(owner,j)
sum_j baseCharge_(owner,j) <= literal G_q owner mass
physicalMass(B_(owner,j), epsilon)
  <= C * epsilon^q * baseCharge_(owner,j).
```

The product atom then supplies the local normal/tangent calculation and the
canonical tail transfer supplies the countable conclusion.  The first two
lines are not outputs of the present allocation API.  Calling them theorem
premises would merely restate the outstanding G1-2/G2-2 bridge.

## Reproducibility

The following focused checks exited zero on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSPromotedComplementTail.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean
lake env lean Research/NoiseSelectedRectification/P2ProductSectionDomination.lean
```

Their printed declarations report only `propext`, `Classical.choice`, and
`Quot.sound` (the empty-base product declaration needs only `propext` and
`Quot.sound`).
