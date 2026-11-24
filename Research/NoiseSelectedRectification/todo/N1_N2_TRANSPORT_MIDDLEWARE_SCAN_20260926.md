# N1/N2 finite-noise transport middleware scan (2026-09-26)

This scan checks whether the active second-stage route still has a small
same-cell finite-noise multiplier or distortion lemma that can be closed
without adding a physical allocation hypothesis.

## Existing closed chain

The algebraic finite-noise chain is already kernel checked:

1. `P2ActualInverseTangentJacobian.haarFactor_mul_actualRawMultiplier_eq_tangent_density`
   identifies the actual inverse multiplier with the tangent/residual Gram
   ratio and the Gaussian weight.
2. `N1GenericFiniteNoiseNormalMultiplierGate.actualRawMultiplier_nonneg`
   proves pointwise nonnegativity.
3. `N1GenericRelativeNormalMultiplierClosure20260925` derives a same-cell
   relative multiplier constant from the strengthened inverse rectangle and
   the forward-coordinate Gram distortion bound.
4. `N1GenericFiniteNoiseIntegratedCharge20260925` integrates the resulting
   standard-Gaussian bound in the same normal coordinate and exports
   `finiteNoiseCellMass_le_mul_principalCharge`.

Thus an additional theorem of the form
`multiplier(p) ≤ C * multiplier(p₀,t)` or its integrated fixed-cell version
would duplicate an existing declaration.

## Boundary that cannot be discharged from current fields

The remaining N2 consumers need transport from the source-side normal
coordinate to the *physical* allocated slice.  The current fields do not
provide any of the following:

* equality (or an a.e. equality) between the disjointified physical cell and
  an inverse-chart image;
* a fixed-slice Hausdorff/coarea identity for that cell;
* an epsilon-dependent physical likelihood density dominated by the same
  intrinsic `G_q` budget.

The obstruction is independent of the local multiplier algebra: source and
physical measures can have different null sets unless an absolute-continuity
gate is supplied (`N2SourcePhysicalAbsoluteContinuityNecessary20260926`).
Likewise, image/disjointification need not commute without an injectivity or
labelled-image premise (`N2DisjointificationImageObstruction20260926`).

## Decision

No new generic transport middleware is registered by this scan.  The
finite-noise multiplier/density part is **closed** under its explicit
strengthened-rectangle caller.  The physical same-cell distortion and
Hausdorff transport remain the existing blocked interfaces
`N2_EPSILON_PHYSICAL_TRANSPORT`, `N2_NORMAL_TO_PHYSICAL_SPEC`, and
`N2_COMMON_PHYSICAL_GQ_MAJORANT`; promoting any of them would require adding
precisely the missing geometric/measure-theoretic hypotheses.

