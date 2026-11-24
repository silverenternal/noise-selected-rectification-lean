# N1 exact fixed-chart area identity: implementation evidence

Source: `P2FixedChartAreaFormula.lean`.
Blueprint: `N1_GEOMETRIC_AREA_ASSEMBLY_BLUEPRINT_20260913.md`.

## Exact new theorems

`hausdorff_image_eq_integral_normDet_of_strict_immersion` proves, on a fixed
Borel set S in a finite-dimensional real inner-product space E,

```
H^(dim E)(f '' S) = ∫_S ofReal(normDet(fderiv f)) dH^(dim E).
```

Its hypotheses are continuity and injectivity of f on S, and at each point
of S the actual strict derivative is injective and its normDet field is
continuous. No local area inequalities or area equality are hypotheses.
Local comparisons come from `P2ContinuousJacobianComparison`; the actual
image measure comes from `P2N1ImagePullbackMeasure`. Both measures live on
the same ambient source. Countable-cover gluing and the proved distortion
limits give the equality, including infinite measure values.

`exists_owned_inverseTangentSlice_area_formula` instantiates that theorem
for the literal NSR-S inverse slice, with the existing clean-stratum and
ownership inputs and the existing target-to-ambient coordinate equivalence.
It derives a strictly positive radius before choosing any Borel subcell.
Every such subcell is stratum-owned and satisfies the exact area equality
with the actual `inverseTangentSliceMetricJacobian`.

## Verification

From the Lake root, the final focused Lean check (session 15939) and the
integrated `lake build` (session 64855) both reached exit 0. The latter
completed **9145 jobs**. Every printed declaration in the new module uses
only `propext`, `Classical.choice`, `Quot.sound`.
Build log: `/tmp/nsr-area-integration-build-20260913.log`.

Source SHA-256:
`2657f1428bc40f930aee6c3c3464f3b0529f102f6a23bf5e4343d5772a6f4d68`.
The new module is registered as a Lake root and explicitly imported by the
trusted-boundary script, which requires both geometric theorem names.
The final integrated boundary command reached exit 0 (session 42624) and
checked **9895 VPSP declarations**, including the required geometric theorem
names, with only the three allowed axioms. Output:
`/tmp/nsr-area-integration-boundary-20260913.log`.
Audit script SHA-256:
`09df1ec37c5441647e62f349292f60558481c2d5cb7f5a7d78c6cdb80ec12cbe`.
Independent semantic review is recorded in
`N1_AREA_SEMANTIC_REVIEW_20260913.md` and found no blocking issue for the
local area node.

## Scope of closure

The **local fixed-slice nonlinear area identity** is now a Lean theorem;
Simon's area formula remains an analytic reference, not an imported axiom.
This resolves the former citation-only obstacle for this local route.
It does not establish the variable-normal inverse-chart/Fubini calculation,
the reciprocal-Gram posterior coefficient for every physical cell, global
intrinsic G_q budgets, or the countable posterior law. N1/G2-1 as a whole,
N2/N3 and N6 remain incomplete.
