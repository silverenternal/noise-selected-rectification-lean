# G1-2 finite saturated-allocation blueprint and countermodel

Date: 2026-09-15

Status: **the existing NSR-S allocation does not derive the needed
normal-saturated, single-charge refinement.** This is a finite blueprint and
countermodel audit. It adds no theorem, changes no parent gate, and does not
revive the retired own-slice target.

Historical-status clarification (2026-09-19): item 2 below refers to the
archival FrozenGram interface. Its declarations now reach `sorryAx` under
transitive replay and are unregistered; use the current owner-incidence atoms
instead. See `G1_2_FROZEN_GRAM_SUPERSESSION_RECONCILIATION_20260919.md`.

## Checked inputs

The current formal chain has three genuinely useful but non-composable facts.

1. `P2NSRSNearLevelPhysicalAllocation` gives a countable Borel,
   pairwise-disjoint allocation of the near-level ambient region.
2. `P2NSRSNearLevelFrozenGramInterface` identifies each cell's literal zero
   trace with its labelled stratum intersection and gives a disjoint,
   single-use family of those traces.
3. `P2ActualPhysicalChargePrelude` controls one full F-derived normal by
   tangent rectangle by its literal slice charge, and
   `P2FinitePhysicalRectangleAggregation` aggregates a finite family only
   with repeated right-hand charges allowed.

The allocation cells have the form

```text
D_i = U_i \\ union_(j < i) U_j,
```

where `U_i` are open ambient canonical sources. This construction proves
Borelness, disjointness, and coverage, but it does not preserve product
saturation in any source chart.

## Finite falsification model

The obstruction occurs already in one product chart `A x T = R x R` with
zero fibre `Z = R x {0}`. Let

```text
U_0 = (-2, 2) x (-1, 1),
U_1 = (-1, 1) x (-3, 3),
D_1 = U_1 \\ U_0.
```

Then `D_1` is Borel and has positive planar Lebesgue measure (it contains
`(-1,1) x (1,2)`), while

```text
D_1 intersect Z = empty.
```

It is therefore impossible to infer from the generic least-index ambient
disjointification either a nonempty base section or an estimate of its
positive ambient Gaussian mass by the charge of its own literal zero slice.
This is the concrete finite form of the Lean guard
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`; it is not
a claim that this exact pair of rectangles is instantiated by every NSR-S
allocation.

## Closest valid construction already available

`P1SaturatedTubeTrace` proves the appropriate mechanism for one injective
chart. Given disjoint base cells `A_i`, it uses

```text
A_i x normal_space
```

as the physical cells. Membership is then constant along every normal ray,
and `tendsto_saturatedTubeIndicator_to_baseTrace_along_normalPath` proves
the trace exactly. This is a derived construction only when its common
injective chart and base allocation have actually been obtained; importing
or restating it with those properties as a new NSR-S hypothesis would not
advance G1-2.

For a finite NSR-S head, the next sufficient construction must derive all of
the following from the actual local inverse charts:

1. a common normal window `N` on each selected chart component;
2. Borel tangent base pieces `T_i` that are pairwise disjoint and whose union
   is the chosen literal slice core;
3. physical pieces represented by `N x T_i` (or Borel subsets with every
   normal section contained in the same `T_i`);
4. exact or explicitly residual-controlled reassembly of the intended
   ambient region; and
5. the existing local COV/Gaussian/Hausdorff calculation on that same
   `T_i`, followed by the literal `G_q` charge comparison.

Items 1--4 are the missing derived redistribution, not harmless measurable
bookkeeping. Item 5 is the G2-2 relative physical/Hausdorff bridge. Once
these are obtained, `P2ProductSectionDomination` and the canonical finite
slice-charge identity can aggregate the base charge without duplication.

## Why no Lean wrapper was added

The product-saturated trace calculation is already kernel-checked in
`P1SaturatedTubeTrace`. A new declaration parameterized by a caller-supplied
common window, base partition, section control, and reassembly would merely
package the unresolved witness. It would have no new NSR-S derivation and
would violate the project rule against promoting a missing redistribution
assumption into an apparent bridge theorem.

## Reproducibility

The following focused replays passed from the repository root on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelPhysicalAllocation.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelFrozenGramInterface.lean
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalChargePrelude.lean
lake env lean Research/NoiseSelectedRectification/P2FinitePhysicalRectangleAggregation.lean
lake env lean Research/NoiseSelectedRectification/P1SaturatedTubeTrace.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean
```

Every printed declaration in this replay reports only `propext`,
`Classical.choice`, and `Quot.sound` (the first saturated membership lemma
uses only `propext`). G1-2 and G2-2 remain `in_progress`.
