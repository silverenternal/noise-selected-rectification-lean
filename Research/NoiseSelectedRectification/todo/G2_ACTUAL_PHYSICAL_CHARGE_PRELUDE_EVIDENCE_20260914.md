# G2 actual physical-to-slice charge prelude evidence

Status: **completed local atom; global G2-2 remains open**.

`P2ActualPhysicalChargePrelude.lean` proves
`exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge`.  At every
literal clean-stratum point it returns one positive-radius F-derived physical
rectangle, a positive and integrable literal Hausdorff zero-slice charge, and
the eventual estimate

```text
physical likelihood mass / epsilon^normalRank
  <= (2*pi)^(normalRank/2) * (2 * slice charge).
```

The proof invokes the checked exact physical intrinsic limit with the constant
test, then takes the upper neighbourhood whose width equals its strictly
positive limiting coefficient.  Consequently the bound concerns literal
ambient likelihood mass and literal Hausdorff charge, without a supplied
physical-mass budget, coarea theorem, nonescape premise, or posterior premise.

It cannot be applied to `nearLevelCanonicalAllocatedCell`: those cells are
ambient disjointifications of open sources and can lose their zero-slice
trace.  `P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`
proves that a positive-volume allocated cell with empty trace admits no bound
by any multiple of its own `sliceCharge`.  The remaining G2-2 obligation is a
measurable refinement or redistribution from allocated cells to these local
rectangles, with a summable charge accounting.  The current result establishes
the per-rectangle analytic ingredient only.

Verification is recorded in
`G2_ACTUAL_PHYSICAL_CHARGE_PRELUDE_CHECK_20260914.log`.  Its transitive axiom
report contains only `propext`, `Classical.choice`, and `Quot.sound`.
