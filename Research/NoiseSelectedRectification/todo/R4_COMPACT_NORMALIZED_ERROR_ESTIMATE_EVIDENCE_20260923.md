# R4 compact normalized error estimate — evidence (2026-09-23)

`R4BranchAdaptedCompactErrorEstimate20260923.lean` is the concrete
composition of the literal branch-adapted R4 reference envelope, the compact
relative first-moment bound, and the normalized-density quotient bound.

For the actual literal reference
`W(y) = weightedNearestGaussianEnvelope ρ δ σ L y`, it assumes the two
contact values satisfy the same floor/cap conditions used by the R4 envelope,
an integrable candidate physical kernel `f`, and the explicit pointwise
comparison

```text
|f(y) - W(y)| ≤ ε (1 + |y|) W(y).
```

It produces the previously formalized compact constant `B ≥ 0`.  If
`ε(1+B) < 1`, it proves the literal normalized Lebesgue bound

```text
∫ | f / ∫f - W / ∫W | ≤ 2 ε(1+B) / (1 - ε(1+B)).
```

The right reference density is definitionally
`normalizedWeightedNearestGaussianEnvelope ρ δ σ L`.  The proof uses the
actual fixed-scale integrability and positive evidence floor of this envelope,
not an abstract probability placeholder.

This is a conditional compact-regime R4 conclusion.  The repository still
has no proved identification of an NSR physical posterior with the candidate
`f`, nor a proof of the required pointwise weighted error; it therefore does
not prove an R4 moving-parameter limit, total-variation convergence, or a
paper-level conclusion.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedCompactErrorEstimate20260923.lean
lake build FlowAArchitectureProofs
```

The module's printed axiom boundary is `[propext, Classical.choice,
Quot.sound]`; it has no `sorryAx`.
