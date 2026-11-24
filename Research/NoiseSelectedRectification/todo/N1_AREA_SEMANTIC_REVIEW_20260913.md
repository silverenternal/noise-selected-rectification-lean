# N1 fixed-chart area semantic review (2026-09-13)

## Scope and checks

Reviewed `P2FixedChartAreaFormula.lean` together with
`P2ContinuousJacobianComparison.lean`, `P2FixedChartLinearImageComparison.lean`,
`P2N1ImagePullbackMeasure.lean`, `P2TopologicalMeasureComparison.lean`, and
`P2LocalMeasureComparison.lean`.  The focused Lean check of
`P2FixedChartAreaFormula.lean` exits 0; the four inspected area/assembly
declarations report only `propext`, `Classical.choice`, and `Quot.sound`.

## Semantic findings

* `hausdorff_image_eq_integral_normDet_of_strict_immersion` is a genuine
  conditional theorem for one fixed map `f : E → F` and one measurable fixed
  domain `S`.  The image measure is defined by `ambientImageMeasure` and is
  rewritten on Borel subcells using continuity and `InjOn`; the target is the
  `finrank E` Hausdorff measure on `F`, while the integral uses the same
  dimensional Euclidean Hausdorff measure on `E`.  `normDet` is the rectangular
  volume factor of `fderiv`, and injectivity of every derivative plus continuity
  of that factor supply the local comparison.  No area equality is passed as a
  hypothesis and no theorem calls itself (directly or indirectly).
* `exists_owned_inverseTangentSlice_area_formula` fixes `x`, the target
  coordinate, and the kernel domain.  It chooses a positive radius before the
  Borel cell, intersects the owned C¹ and Jacobian-window radii, and applies the
  preceding fixed-map theorem to every measurable cell in that one closed ball.
  The image measure is `μHE[n]` in the ambient codomain and the integral is
  `μHE[n]` on the `n`-dimensional kernel; `n` is the kernel `finrank`.  Its
  density is the actual rectangular `normDet` of the inverse tangent slice,
  via `inverseTangentSliceMetricJacobian`, not a normal Gram determinant.
* The comparison modules only prove secant/frozen-Jacobian or continuous-density
  inequalities.  The pullback module is a measure-construction rewrite, and the
  local/countable-cover modules perform measure gluing.  None assumes the
  nonlinear area identity or a target local bound as an input.
* All radii are explicitly positive (`r > 0`) and are selected before the
  arbitrary measurable subcell.  There is no vacuous-radius route.  The
  fixed-chart map remains the same map throughout each theorem; no recentering
  is hidden in the assembly interface.

## Gate disposition

The **exact local area subnode** (one owned inverse-tangent slice, one fixed
positive neighbourhood, all measurable subcells) is semantically sound and may
be marked closed when the ledger records the focused Lean evidence.  This does
**not** close N1 globally: normal-coordinate covariance, countable global
assembly/tail control, and the downstream global law remain outstanding.

## Remaining caveat

The theorem is conditional on the existing owned C¹, injectivity, and positive
continuous-Jacobian interfaces.  Those interfaces must still be connected to
the full geometric construction before any global N1 or final theorem is
claimed.
