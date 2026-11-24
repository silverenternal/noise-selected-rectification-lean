# N1 fixed-chart linear-image comparison: evidence

Status: `passed` for the named local proof nodes; N1/A3 area equality remains
`in_progress` and no parent gate is promoted.

## Source and check

- Source: `P2FixedChartLinearImageComparison.lean`.
- SHA-256: `735ec7f44a29307bfaad17f837ed70536a5e054c8fca3c7374b7ab9ed30521f6`.
- Blueprint: `todo/N1_FIXED_CHART_LINEAR_IMAGE_BLUEPRINT_20260913.md`.
- From Lake root: `lake env lean Research/NoiseSelectedRectification/P2FixedChartLinearImageComparison.lean`.
- Result: exit 0; both exported principal theorems print exactly
  `propext`, `Classical.choice`, `Quot.sound`.
- Captured output: `todo/N1_FIXED_CHART_LINEAR_IMAGE_CHECK_20260913.log`.
- Scope: direct Lean source elaboration and transitive axiom inspection of
  the new principal theorems. This is not a claim of a global build or of
  import coverage in the project's separate trusted-boundary scan.

## New proved mathematics

1. `exists_closedBall_relative_secant_remainder`: injectivity of a finite
   dimensional strict derivative L supplies its lower norm bound; strict
   differentiability then gives a positive radius on which the two-point
   error is at most δ times `‖L(u-v)‖`.
2. `relative_secants_of_remainder`: two-sided `(1±δ)` secants relative to L.
3. `hausdorffMeasure_image_le_of_relative_secant` and its Euclidean version:
   compare two literal image sets, via a selected inverse only on the
   verified image. No Jacobian identity is assumed here.
4. `exists_closedBall_frozenJacobian_bounds`: combine this comparison with
   Mathlib's **linear** rectangular Hausdorff image formula. On all subcells
   C of the radius, with k = dim E and J(x) = normDet L,

   `H^k(f(C)) ≤ (1+δ)^k ofReal(J(x)) H^k(C)` and

   `ofReal(J(x)) H^k(C) ≤ (1-δ)^(-k) H^k(f(C))`.

5. `exists_owned_fixedChart_everyPoint_frozenJacobian_bounds`: a genuine
   NSR-S specialization. Intersect the existing owned C¹ ball with the
   positive-Jacobian ball. At **every point u of this one fixed domain**,
   the derivative of the unchanged `inverseTangentSlice data hclean x`
   is strict and injective. Thus item 4 holds with its actual rectangular
   Jacobian at u. The base x is not replaced with the varying point u.

## Remaining exact-area gap

The old obstacle that only the original base has an isometric derivative is
removed for local image-mass bounds. To obtain a nonlinear area identity,
combine continuous positive J on the fixed chart with frozen-J bounds to
compare image measure and the actual integral on each small Borel subcell,
extract a countable cover of that fixed domain, disjointify, sum both fixed
measures, and pass the distortion factor to one. Image measurability and
finite/countable measure assembly must be proved explicitly. None of those
steps follows by shrinking one cell at the original base.
