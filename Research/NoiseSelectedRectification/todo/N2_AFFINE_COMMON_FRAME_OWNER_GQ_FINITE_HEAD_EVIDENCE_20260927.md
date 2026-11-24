# N2 affine common-frame owner-`G_q` finite-head bridge (2026-09-27)

## Artifact

`N2AffineCommonFrameOwnerGqFiniteHead20260927.lean` exports

* `affine_finset_physical_coefficient_le_ownerGq_budget`; and
* `affine_finset_physical_coefficient_toReal_le_ownerGq_budget`.

For every certified affine allocation `A` and finite head `s`, the sum of the
normalized physical zero-fibre coefficients on `s` is bounded by the literal
closed-grid owner budget
\[
  4\sqrt{2\pi}.
\]
The proof uses exact coefficient conservation (`tsum = 1`) from the common
affine product frame and the independently evaluated literal owner mass
`4*sqrt (2*pi) > 1`.

## Scope and boundary

This is an affine finite-head bridge only. It does not identify the
finite-noise likelihood with the intrinsic `G_q` integrand, does not provide a
generic nonlinear physical majorant, and does not close
`N2_EPSILON_PHYSICAL_TRANSPORT` or the generic `N2_COMMON_PHYSICAL_GQ_MAJORANT`
task. In particular, the factor `4*sqrt(2*pi)` is a literal budget upper bound,
not the actual evidence coefficient (which is separately proved to be `1`).

## Verification

* `lake env lean Research/NoiseSelectedRectification/N2AffineCommonFrameOwnerGqFiniteHead20260927.lean` passes.
* The printed declarations use only `propext`, `Classical.choice`, and
  `Quot.sound`.
* The module is registered in `lakefile.lean` for project builds.

