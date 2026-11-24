# N1 affine joint-image tangent-base producer semantic audit (2026-09-24)

## Literal-object alignment

For each `p : ℕ × ℕ`, the base names exactly
`affineJointImage A hnonescape hne p`.  The same `A`, `hnonescape`, `hne`, and
`p` occur in the base definition, image equality, volume equality, and final
coefficient statement.  No canonical child, larger slice, independently
selected centre, or surrogate measure replaces that cross-image.

The horizontal map is the existing `affineSheetHorizontalParam`; its range is
the literal affine zero fibre, and its registered pushforward measure is
ambient `H¹` restricted to that same fibre.

## Disjointification audit

The cross-images are already pairwise disjoint over the full pair index.
Their inverse images are therefore pairwise disjoint.  The theorem
`pairDisjointifiedTangentBase_eq_of_pairwise` verifies from the literal
`Nat.pair`/`Nat.unpair` ordering that ordered subtraction changes no base.
Thus no area is silently lost during ownership assignment.

The cross-image union is the entire zero fibre, so both the parent real bases
and their pair-owned versions have union exactly `Set.univ : Set ℝ`.  This
is the complete tangent-axis cover needed by the explicit fibrewise tube.

## Exact area conclusion

The owned base satisfies

```text
volume (pairDisjointifiedTangentBase base p) =
  H¹ (affineJointImage A hnonescape hne p).
```

This is stronger than an unweighted inequality and uses the exact same pair.

## Coefficient obstruction

Multiplication by `c p.1` is not automatic.  The current project hypotheses
allow coefficients below one because they give an upper floor bound
`c i ≤ G_q(z)`, not `1 ≤ c i`.  The unconditional iff theorem shows that
the requested bound contains precisely the still-missing scalar inequality.
The conditional theorem closes it under `1 ≤ c p.1`; no claim is made that
the current closed-grid coefficient has this property.
