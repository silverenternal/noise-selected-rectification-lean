# R7 physical selected-candidate escape-density bridge — blueprint

**Stage:** 02 coordinate/reference bridge.  
**Status:** `passed` as a scoped coordinate-density transport atom.

## Exact Lean-facing statement

For `L beta A : ℝ`, `T : ℕ → ℝ`, `n : ℕ`, and explicit premises

```lean
hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n
hA : 0 < A
```

prove

```lean
escapeProjected A
  (Measure.map (r7PhysicalToTaggedMap L beta)
    (r7SelectedRootPhysicalCandidateMeasure L beta T n)) =
  (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
    (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n)))
```

## Predecessor edges

1. `R7SelectedRootTaggedCandidateDensity20260923.cand L beta T n hhead`:
   the physical selected candidate maps to
   `r7TaggedTargetReference.withDensity (Q L beta T n)`.
2. `R7AEInverseFactor20260924.escapeProjected_Q_eq_escapeInverseDensity`
   under `hA`: that tagged `Q` law has the displayed escape-coordinate
   density.

## Atomic proof skeleton

1. Rewrite the physical-to-tagged pushforward using `cand` and `hhead`.
2. Apply the already kernel-checked `Q` escape-density representation with
   `hA`.

## Failure gate and non-claims

Without `hhead`, `cand` is unavailable, so no physical-candidate statement is
licensed.  Without `hA`, the positive escape-coordinate representation is
unavailable.  This atom proves only equality of the named pushed-forward
measure and named `withDensity` measure.  It does **not** prove a D–Q
comparison, `L¹`, conventional/setwise TV, Scheffé, any limiting statement,
root/cutoff alignment, or a manuscript claim.
