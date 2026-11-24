# R7 physical raw square-branch restriction/interchange — evidence (2026-09-23)

## Status

**Completed, focused Lean atom.**  This records a finite-window raw-measure
restriction/pushforward identity.  It does not assert an exhaustion result, a
normalized posterior-coordinate law, total-variation convergence, novelty, or
submission readiness.

## New checked module

`Research/NoiseSelectedRectification/R7PhysicalRawSquareBranchInterchange20260923.lean`

The module imports, but does not register itself in, the existing R7 target
branch bridge.  It therefore remains suitable for focused review before the
main replay/manifest owner decides whether to register it.

## Exact objects and Borel conditions

For `L beta : ℝ`, the normal skew map is

```lean
r7NormalSkewMap L beta (x, y) = (x, r7NormalScale L beta x y)
```

with checked lemma `measurable_r7NormalSkewMap`.

For every Borel normal window `J` (`hJ : MeasurableSet J`) and every real
`a b`, the atom defines the literal source preimages

```lean
r7SourcePositiveSquareBranchPreimage L beta J a b =
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7PositiveSquareBranchSet a b

r7SourceNegativeSquareBranchPreimage L beta J a b =
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7NegativeSquareBranchSet a b
```

and proves both Borel (`MeasurableSet`) obligations.  The target branch sets
are the existing Borel finite square windows.  No hidden condition such as
`0 < a` is needed for this raw restriction interchange; that condition is
still required later by the branch square-change-of-variables theorem.

## Exact COV/restriction conclusions

For Borel `J`, the following checked identities hold:

```lean
map_r7RawPositiveSquareBranchPreimage_eq_targetBranch
map_r7RawNegativeSquareBranchPreimage_eq_targetBranch
```

Concretely, the first says

```text
map normalSkew
  (rawPhysical.restrict (normalWindow ∩ normalSkew⁻¹'(positiveSquareBranch)))
= targetPositiveSquareBranch.
```

The negative theorem is the analogous negative-branch statement.  The proof
uses `Measure.restrict_restrict`, `Measure.restrict_map`, the already checked
raw-normal-window skew COV, and the existing target-density restriction
identification.  Thus it is an exact preimage/restriction interchange, rather
than an informal transfer of a restriction across a non-injective map.

## Finite-mass certificates

The module proves finite mass separately for both raw source restrictions,
using the prior checked theorem `scalarPhysicalRawMeasure_isFinite`.  It then
proves finite mass of each target branch through its exact map identity:

```lean
r7SourcePositiveSquareBranchPreimage_isFinite
r7SourceNegativeSquareBranchPreimage_isFinite
r7TargetPositiveSquareBranch_isFinite
r7TargetNegativeSquareBranch_isFinite
```

These certificates are valid for Borel `J` in the target statements and do
not substitute a local `Icc` COV theorem for global raw finiteness.

## Focused replay

Executed from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7PhysicalRawSquareBranchInterchange20260923.lean
```

Result: exit code `0`.  The two exported map theorems print only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears.

## Completed branch composition

The module also composes the interchange with the existing finite tagged-square
COV.  Under the explicit finite-square conditions `0 < a` and `a ≤ b`, it
proves:

```lean
map_squareSignJointMap_map_r7RawPositiveSquareBranchPreimage
map_squareSignJointMap_map_r7RawNegativeSquareBranchPreimage
```

These map the normal-skew image of each finite physical raw source preimage
through `squareSignJointMap` to the respective positive/negative tagged common
square-coordinate branch.  This is the requested concrete physical-raw branch
map, retaining the normal skew as a separate measurable map.

## Next bridge

Compose each map identity with
`map_r7TargetPositiveSquareBranch_Icc` or
`map_r7TargetNegativeSquareBranch_Icc` under the explicit conditions
`0 < a` and `a ≤ b`.  The resulting statement can transport a **finite
physical raw branch** under the composite normal-skew then tagged-square map.
It still must keep the two sign tags, handle the zero fibre separately, and
must not be called a full normalized posterior law.
