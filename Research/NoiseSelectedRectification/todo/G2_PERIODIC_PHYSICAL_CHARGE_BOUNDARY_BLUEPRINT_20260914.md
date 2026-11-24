# G2 periodic physical-charge boundary

## Positive-instance target

For the periodic mixed-codimension witness, package two independently
verified facts about the *literal* periodic construction:

1. the countable union of explicit isolated physical boxes has an
   `epsilon^2` unnormalised mass bound with a derived summable Gaussian
   branch coefficient;
2. the literal NSR-S closed-grid intrinsic `G_q` Hausdorff budget is finite.

This gives a concrete positive witness in which both the physical tail and
the intrinsic budget are real, checked quantities.

## Required boundary

Do not assert that the physical Gaussian coefficient is a `sliceCharge`, or
that the P1 boxes are `nearLevelCanonicalAllocatedCell`.  The existing P1
bound uses explicit translation COV and a prior envelope, while the NSR-S
budget uses the live closed-grid/Taylor integrand on literal strata.  The
repository contains no measurable refinement map from the P1 box partition
to the F-derived local rectangles, nor a pointwise comparison from the box
envelope to the actual Hausdorff slice charge.

The independent theorem must therefore package coexistence only.  A later
bridge needs to provide: (i) a measurable assignment of every retained
physical box portion to local F-rectangles, (ii) a measure/COV identity for
that assignment, and (iii) a summable comparison to the same live intrinsic
charge used by the closed-grid budget.

## Acceptance

Direct Lean build, axiom print, evidence describing the positive result and
the precise non-identification boundary.
