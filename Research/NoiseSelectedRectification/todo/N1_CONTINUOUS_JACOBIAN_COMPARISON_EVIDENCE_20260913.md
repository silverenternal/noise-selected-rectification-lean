# N1 continuous-Jacobian image/integral comparison evidence

Status: the named local nodes are `passed`. Exact nonlinear area equality
and the parent N1 gate remain unfinished.

Source: `P2ContinuousJacobianComparison.lean`.
SHA-256: `ae1821d590721292bf14c97ba977cdb366f3868564b53db22ad5f0a29be8b1c4`.
Blueprint: `todo/N1_CONTINUOUS_JACOBIAN_COMPARISON_BLUEPRINT_20260913.md`
(written before this source).

Check from Lake root:
`lake env lean Research/NoiseSelectedRectification/P2ContinuousJacobianComparison.lean`.
Final captured run: session `74189`, explicitly polled to terminal exit 0.
Log: `todo/N1_CONTINUOUS_JACOBIAN_COMPARISON_CHECK_20260913.log`.
Both principal theorems print exactly `propext`, `Classical.choice`,
`Quot.sound`. This is a focused source check and transitive axiom inspection,
not a report about the coverage of the separate project trusted scan.

## Proven chain

- `exists_closedBall_relative_integral_window`: continuous positive J at x
  supplies one positive radius, chosen before all measurable subcells C,
  with `(1-δ)ofReal(J(x))μ(C) ≤ ∫_C ofReal(J) ≤ (1+δ)ofReal(J(x))μ(C)`.
- `exists_closedBall_image_integral_comparison`: for a strict immersion,
  use the already-proved frozen-Jacobian image bounds on the intersection
  of that ball and the integral-window ball. The density is the actual
  `normDet(fderiv f)`, not a user-chosen dominating function. It proves
  `H(f(C)) ≤ (1+δ)^k/(1-δ) ∫_C J` and
  `∫_C J ≤ (1+δ)(1-δ)^(-k) H(f(C))` with the displayed ENNReal versions of
  these factors and no finite-mass assumption. Cancellation uses only the
  finite positive number `ofReal(1-δ)`.
- `exists_owned_fixedChart_everyPoint_image_integral_comparison`: intersect
  existing owned C¹, continuous J, and positive J neighborhoods. At every
  point u of this one fixed owned domain, the unchanged actual
  `inverseTangentSlice data hclean x` has the above local comparison for
  every tolerance 0<δ<1 and every measurable subcell of the derived radius.
  Neither the map nor original base x is replaced as u varies.

## Remaining obligations

The coefficients tend to one by elementary continuity, but this module does
not claim that limit theorem, build a fixed image pullback measure, establish
Borel-image compatibility with it, or extract a countable topological cover.
Combine those explicit steps with `P2LocalMeasureComparison` to prove exact
area equality on the fixed domain. Later physical tube/Fubini/owner-tail
assembly is still separate from even that area identity.
