# G1-2/G2-2 finite physical rectangle aggregation

Date: 2026-09-15

Status: **proved as a finite compact-core atom; insufficient for the live
ambient-allocation bridge.**

## Atomic target

The already proved local theorem
`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge`
controls one F-derived compact physical rectangle by that rectangle's literal
zero-slice charge.  The finite-core cover theorem provides finitely many such
rectangles around a compact subset of one literal stratum.  The target here
was the smallest valid aggregation step:

```text
finite union of measurable local rectangles
  <= sum of their nonnegative local physical masses
  <= sum of their eventually valid local slice-charge bounds.
```

No step in this target assigns a charge to a disjoint ambient allocation cell.

## New kernel-checked declarations

`P2FinitePhysicalRectangleAggregation.lean` adds:

1. `integralOn_biUnion_finset_le_sum`: a finite measurable union has at most
   the sum of its nonnegative set integrals.  The proof peels off
   `U \ R_a`, uses `setIntegral_union`, and bounds that remainder by `U`.
2. `eventually_integralOn_biUnion_finset_le_sum`: finite local eventual
   bounds hold simultaneously through `eventually_finset_ball`, then bound
   the integral on their union.
3. `eventually_integralOn_compact_core_le_sum`: any measurable compact-core
   set contained in that finite union inherits the same eventual finite sum.
   This makes the local estimates usable on a selected compact literal core;
   repeated rectangle charges are still deliberately retained.

The second declaration is the usable finite-blueprint composition: a finite
family of local physical charge rectangles can be aggregated once global
integrability for the selected finite union is supplied.  The relevant local
Gaussian weighted integrability on compact rectangles is already available
from `GaussianPriorCompatibility.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact`.

## Falsification boundary

This atom intentionally counts overlapping rectangle charges repeatedly.
For two identical positive-charge rectangles, its right side is twice the
same charge while the union is only one rectangle.  Thus it cannot provide:

- a single-use intrinsic-charge accounting inequality;
- a refinement of `nearLevelCanonicalAllocatedCell`;
- coverage, exact reassembly, or a.e.-reassembly of an ambient source head;
- a normal-section control witness for a disjointified allocated cell.

The empty-own-slice counterexample in
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice` still
rules out converting this finite union estimate into an own-slice bound for
arbitrary allocated ambient cells.  Therefore the result does not change the
retirement of that false target.

## Gate impact

The new finite aggregation can be used after a compact literal-stratum core
has been chosen and locally covered.  It is a reusable compact-core
predecessor, but it does not derive the required measurable redistribution,
relative coarea/Hausdorff identification, or tail-usable single-charge
budget.  G1-2 and G2-2 remain `in_progress`.

## Reproduction

From `/home/hugo/codes/noise-selected-rectification-lean`:

```sh
lake env lean Research/NoiseSelectedRectification/P2FinitePhysicalRectangleAggregation.lean
lake build Research.NoiseSelectedRectification.P2FinitePhysicalRectangleAggregation
lake env lean scripts/NSRTrustedBoundary.lean
```

The focused check printed only `propext`, `Classical.choice`, and
`Quot.sound` for both declarations.  The registered-module build passed
`8821` jobs, and the transitive boundary audit checked `11187` VPSP
declarations.
