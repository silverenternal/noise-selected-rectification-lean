# G2 periodic physical-charge boundary evidence

Status: **completed periodic positive-instance package; no physical-to-charge
identification**.

`P2NSRSPeriodicPhysicalChargeBoundary.lean` proves
`periodic_isolatedPhysicalTail_and_intrinsicBudget`.  For every `q`, it
packages the following independently checked facts for the literal periodic
witness:

1. `periodicIsolatedGaussianBudget` is summable;
2. the actual countable union of P1 isolated physical boxes has unnormalised
   mass at most its derived summable coefficient times `4*pi*epsilon^2`;
3. the same NSR-S skeleton has a finite literal closed-grid intrinsic `G_q`
   budget.

The physical estimate is not a proxy: its upstream proof uses the literal
open boxes, enlarges them to explicit closed translation-coordinate boxes,
uses unit-Jacobian change of variables, proves the two-normal Gaussian
estimate, and sums the actual disjoint ambient integrals.  The intrinsic
budget is separately the live closed-grid/Taylor Hausdorff budget on the
periodic sheet and isolated roots.

This does not close G2-2.  No theorem currently identifies the P1 Gaussian
branch envelope with `periodicIsolatedIntrinsicGqValue`, a `sliceCharge`, or
the coefficient returned by `P2ActualPhysicalChargePrelude`.  Nor is there a
measurable map assigning the P1 sheet/box partition to the F-derived local
rectangles or to `nearLevelCanonicalAllocatedCell`.  The minimal missing
bridge is a measurable refinement plus COV/disintegration identity and a
summable comparison to the *same* live Hausdorff charge.  Existing P1 physical
tail and P2 intrinsic-budget proofs therefore coexist but cannot be composed
as an NSR-S physical-charge theorem.

Verification is in `G2_PERIODIC_PHYSICAL_CHARGE_BOUNDARY_CHECK_20260914.log`.
The transitive axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.
