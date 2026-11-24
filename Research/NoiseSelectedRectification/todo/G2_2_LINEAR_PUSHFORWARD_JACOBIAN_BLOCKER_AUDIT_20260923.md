# G2-2 linear pushforward/Jacobian audit — 2026-09-23

## Scope

This audit checks whether the G2-2 restricted-pushforward premise can be
obtained merely from the finite-dimensional rank-selected derivative
coordinate equivalence and the `WithLp` set identification.

## Checked result

`G2_2LinearPushforwardJacobianFalsification20260923.lean` compiles with
standard Lean axioms only.  It proves:

```lean
map_withLpOfLp_restrict_eq_restrict_image
```

For every Borel `C : Set (WithLp 2 (A × K))`, the actual `WithLp.ofLp` map
sends `volume.restrict C` exactly to
`volume.restrict (WithLp.ofLp '' C)`.  This is the valid restricted transport
for the Euclidean-product-to-raw-product leg; it follows from
`WithLp.volume_preserving_ofLp` and `Measure.restrict_map`.

The same file also kernel-checks:

```lean
scalar_two_map_volume_ne_volume :
  Measure.map (fun x : ℝ => 2 * x) volume ≠ volume
```

The proof evaluates both measures on `[0,1]`, using
`Real.map_volume_mul_left`; their values are `1/2` and `1`.

## Consequence for the live G2-2 bridge

The preceding map

```lean
euclideanRankSelectedProductDerivativeEquiv data.forward hf x
```

is a general `ContinuousLinearEquiv`.  Its normal component contains the
invertible frozen normal derivative; it is not shown, and in general is not,
a linear isometry.  The word “orthogonal” in the source chart records the
kernel/range splitting and tangent projection.  It does not make the normal
singular scales equal to one.

Therefore the set equality

```lean
WithLp.ofLp ∘ e '' (e ⁻¹' (chart '' cell)) = canonicalOwnedCoordinateSubcell …
```

and finite-dimensional bijectivity do **not** imply the unweighted premise

```lean
Measure.map transport (volume.restrict coordinateCell) =
  (normalMeasure.prod tangentMeasure).restrict canonicalCell
```

in `G2_2RefinedEuclideanProductMeasureTransport20260923`.  The scalar map
`x ↦ 2x` is already a countermodel to that inference.

## What remains required

To discharge the premise from geometry, a later theorem must state and prove
the correct Jacobian-adjusted measure transport for the full map
`WithLp.ofLp ∘ e`, with the frozen normal determinant retained in the density,
or explicitly choose source/target measures normalized so that this equality
holds.  The nonlinear inverse-chart density must then be recombined with this
linear factor exactly once.  The current COV density for `Xi ∘ e` must not be
reused as though it supplied an unweighted pushforward of `e`.

Mathlib provides the exact `WithLp` volume-preserving leg used above.  Its
standard same-space determinant/COV results do not turn a cross-type general
`ContinuousLinearEquiv` into an unweighted volume-preserving map; an explicit
normal determinant/basis-orientation transport remains the missing atom.

## Disposition

**blocked (measure-level geometry):** the project has closed the `WithLp`
restricted transport and has a formal scalar falsification of the stronger
unweighted claim.  It has not derived the required Jacobian-normalized
pushforward for the rank-selected derivative equivalence, so no G2-2
completion or general normal×tangent mass identity is claimed.

## 2026-09-23 weighted-transport follow-up

`G2_2JacobianWeightedLinearTransport20260923.lean` now supplies the relevant
same-type Mathlib COV specialization: `volume.restrict C`, weighted by the
literal absolute determinant of a continuous linear equivalence, pushes to
`volume.restrict (e '' C)`.  It also supplies the cross-type identity into the
calibrated measure `Measure.map e volume` and makes the passage to a specified
target measure conditional on a literal equality of measures.

This narrows the live task without closing it.  The G2-2 derivative map has a
differently typed normal×tangent target, so the same-type determinant theorem
is not a proof of its calibration.  A later proof must compute the actual
pushforward/Radon--Nikodym factor (or define target measures so that the
calibration equality holds), then combine it exactly once with the nonlinear
inverse-chart Jacobian.  The unweighted `hpushforward` is still not derived.
