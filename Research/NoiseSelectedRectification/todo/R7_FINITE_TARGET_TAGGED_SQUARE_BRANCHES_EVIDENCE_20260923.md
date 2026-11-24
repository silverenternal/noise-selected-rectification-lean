# R7 finite target tagged-square branches — evidence (2026-09-23)

`R7FiniteTargetTaggedSquareBranches20260923.lean` is an unregistered atomic
R7-COV-4 contribution.  It imports the physical-source bridge, target-density
bridge, and jointly weighted tagged-square transport.  It does **not** assert
a whole-line reassembly, a zero-fibre statement, normalization, a posterior
law, or TV convergence.

## Certified composition

For every Borel normal window `J`, the module composes the previous two
bridges:

```lean
map_r7RawNormalWindow_eq_targetJointDensity
```

It proves that the physical raw measure restricted to the normal window,
pushed by `(x,y) ↦ (x, r7NormalScale L beta x y)`, is exactly

```lean
(volume.prod volume).withDensity (r7TargetJointDensity L beta J)
```

The latter density factors pointwise through `(x^2,u)`.

For every finite square window `Icc a b` with `0 < a ≤ b`, it then proves the
positive, negative, and two-tag branch COVs:

```lean
map_r7TargetPositiveSquareBranch_Icc
map_r7TargetNegativeSquareBranch_Icc
map_r7TargetTwoSquareBranches_Icc
```

The source branches are literal restrictions of that same target joint density:

```lean
r7TargetPositiveSquareBranch_eq_restrict_targetDensity
r7TargetNegativeSquareBranch_eq_restrict_targetDensity
```

Thus the intermediate target density is not silently replaced by a proxy.

## Measure-convention result

The finite tagged-square theorem has target base

```lean
target (Icc a b) =
  (volume.withDensity (fun t => ENNReal.ofReal (squareCoordinateJacobian t)))
    |>.restrict (Icc a b)
```

rather than bare `volume`.  Therefore the final tagged branch density is
`r7TargetJointSquareDensity` relative to `target (Icc a b).prod volume`; when
expressed relative to `volume.prod volume`, it includes the additional factor
`ENNReal.ofReal (squareCoordinateJacobian t)`.  The Lean definitions retain
that factor in the base measure.  This is a convention alignment, not an
identification of the tagged target with plain Lebesgue density.

## Remaining boundary

The current theorem cannot push a *restricted physical source branch* straight
through both COVs: that would require a proved restriction/pushforward
interchange for the normal skew map on the square-branch preimage, followed by
finite-window branch reassembly and a zero-fibre-null result.  The certified
result instead gives the exact post-skew density first, then its two explicit
nonzero finite square restrictions.  Exhaustion, the zero fibre, and
normalization remain open.

## Focused verification

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteTargetTaggedSquareBranches20260923.lean
rg -n '\\bsorry\\b|sorryAx' \
  Research/NoiseSelectedRectification/R7FiniteTargetTaggedSquareBranches20260923.lean
```

The Lean check passed on 2026-09-23.  The `#print axioms` line for the
reassembled theorem reported only `propext`, `Classical.choice`, and
`Quot.sound`; the source file contains no `sorry` or `sorryAx`.

The module, its finite-product zero-fibre prerequisite, and the G2 rectangle
mass atom are registered. Full replay passed at 9,684 jobs; trusted boundary
checked 13,466 VPSP declarations; coverage was 531 cited / 1,034 local /
0 missing / 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_r7_branches.json` SHA-256:
`6d14fae49781f6013fbe902b8fe577df65b85e789ae23a34423c8f4e0a8b65a8`.
