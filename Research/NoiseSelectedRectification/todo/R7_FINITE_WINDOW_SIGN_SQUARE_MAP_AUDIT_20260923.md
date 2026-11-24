# R7 finite-window sign-square `Measure.map` audit (2026-09-23)

## Target

For a Borel square-coordinate window `J` bounded away from `0`, define

```lean
μJ = volume.restrict (Ioi 0 ∩ (fun x : ℝ => x^2) ⁻¹' J)
νJ = (volume.withDensity (fun t => ENNReal.ofReal ((2 * sqrt t)⁻¹))).restrict J.
```

The desired positive-branch statement is

```lean
Measure.map (fun x : ℝ => x^2) μJ = νJ.
```

A sign-labelled version follows by composing the target with `t ↦ (t, 1)`;
the negative branch needs the analogous reflection argument.

## What is already available

`R7ScalarSquareGaussianCoordinate20260923.integral_Ioi_comp_square_eq_squareCoordinate`
proves, for every real-valued `h`, the Bochner equality

```lean
∫ x in Ioi 0, h (x^2) = ∫ t in Ioi 0, (2 * sqrt t)⁻¹ * h t.
```

`R7MeasureMapFromIntegrals20260923.map_eq_of_indicator_integral_eq` upgrades
indicator identities to a map equality if both measures are finite.

For `h = (J ∩ s).indicator 1`, these two facts give exactly the intended
indicator identity at the mathematical level.  A window such as
`J = Icc a b`, `0 < a ≤ b`, makes both measures finite: the source lies in
`[sqrt a, sqrt b]`, and the target density is bounded by `(2 * sqrt a)⁻¹`.

## Checked Lean assembly

`R7FinitePositiveBranchMap20260923.lean` now completes the three transport
rewrites.  For every Borel `J`, it defines exactly the source and target shown
above and kernel-checks

```lean
Measure.map squareMap (source J) = target J
```

under the two explicit hypotheses `source J univ ≠ ⊤` and `target J univ ≠ ⊤`.
The proof has separate checked lemmas for the source indicator rewrite, the
`withDensity` target rewrite (including vanishing of the density off `Ioi 0`),
and the indicator transport, then invokes the previously registered finite
indicator-to-map bridge.

`R7IccFinitePositiveBranch20260923.lean` now supplies the missing explicit
bounded-interval instantiation: for `0 < a ≤ b` it bounds source support by
`Icc 0 (sqrt b)`, bounds the Jacobian density by its value at `a`, proves both
total masses finite, and invokes the conditional map theorem. The
arbitrary-Borel module remains conditional; the new result applies only to
closed positive windows separated from zero.

## Honest disposition

**passed / explicit finite positive-window map.** The `Icc a b` finite source
and target assumptions are now proved when `0 < a ≤ b`; the whole-half-line
formula is still not a `Measure.map` equality. This result does not promote
R7, establish a joint two-branch law, cross the zero fibre, or identify any
measure with the original nonlinear physical posterior.

## Reproduction

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7FinitePositiveBranchMap20260923.lean
lake build Research.NoiseSelectedRectification.R7FinitePositiveBranchMap20260923
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification
```
