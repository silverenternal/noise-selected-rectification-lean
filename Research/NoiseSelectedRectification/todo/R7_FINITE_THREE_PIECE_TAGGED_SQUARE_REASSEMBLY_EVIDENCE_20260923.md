# R7 finite three-piece tagged-square reassembly — evidence (2026-09-23)

**Status:** focused Lean check passed; finite target-density reassembly only.

`R7FiniteThreePieceTaggedSquareReassembly20260923.lean` closes the explicitly
scoped finite branch-reassembly atom following the target-density bridge.  For
any `L`, `beta`, Borel normal window `J`, and `0 < a ≤ b`, it names the
positive, negative, and isolated zero branches in the target `(x,u)`
coordinates and proves the exact restriction identity

```lean
r7TargetJointDensity_restrict_threePiece_eq
```

for their declared disjoint union.  The positive and negative terms are the
literal finite target-density restrictions previously certified by
`R7FiniteTargetTaggedSquareBranches20260923`; the third term is retained
explicitly before it is removed.

The zero term is proved to be the zero measure:

```lean
r7TargetJointDensity_zeroSquareBranch_eq_zero
```

This uses the product-Lebesgue zero-fibre result, hence is a result about the
actual target joint density rather than an informal dismissal of `x = 0`.
Finally,

```lean
map_r7TargetJointDensity_restrict_threePiece_eq_twoTaggedBranches
```

maps the complete declared three-piece restriction through
`(x,u) ↦ (x^2, sign x, u)`.  Its image is exactly the sum of the positive and
negative tagged target-coordinate branches; the zero image is removed only
by the proved nullity theorem.  The square-coordinate Jacobian remains in
`r7TargetSquareCoordinateBranch`'s `target (Icc a b)` base measure.

The scope is intentionally finite and post-skew: the three-piece window is
literally `positive ∪ negative ∪ {x = 0}`.  With `0 < a`, the retained zero
piece lies outside the positive square annulus, but retaining and proving its
nullity gives the explicit three-way measure identity needed by subsequent
finite branch composition.  No claim is made that this is a whole-line
partition, that physical-source restrictions commute through the skew map,
that normal windows exhaust, or that it identifies a normalized posterior or
TV limit.

Focused verification, from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7FiniteThreePieceTaggedSquareReassembly20260923.lean
rg -n '\\bsorry\\b|sorryAx' \
  Research/NoiseSelectedRectification/R7FiniteThreePieceTaggedSquareReassembly20260923.lean
```

Both checks passed on 2026-09-23.  The two printed theorem axiom reports
contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`
occurs.  This atomic file is deliberately left for parent-level registration
and full-tree replay.
