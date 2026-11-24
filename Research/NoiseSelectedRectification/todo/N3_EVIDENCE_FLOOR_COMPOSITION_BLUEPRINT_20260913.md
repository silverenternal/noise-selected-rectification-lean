# N3 evidence-floor composition blueprint (2026-09-13)

## Target

Compose a positive rescaled limit on one literal promoted, owned cell with
the actual finite-noise evidence identity.  If
`∫_cell likelihood / ε^q → L` for `L > 0`, then eventually the full evidence
is at least `(L/2) ε^q`.

## Required hypotheses

The cell must be a member of the canonical shared allocation, hence Borel;
the source measure is a probability measure; and the literal Gaussian
likelihood is nonnegative and integrable.  No chart Jacobian, selected-core
posterior, or separately postulated denominator floor is allowed in this
composition.  The positive-cell limit itself remains an upstream N1/N3
obligation.

## Proof route

1. Use convergence to `L` and `L > 0` to obtain eventually
   `L/2 ≤ (∫_cell likelihood)/ε^q` on `ε > 0`.
2. Multiply by the positive `ε^q`.
3. Bound the cell integral by the full integral using nonnegativity.
4. Rewrite the full integral definitionally as the actual energy-gap
   evidence.

The resulting Lean declaration is
`eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit` in
`P2NSRSPromotedComplementTail.lean`.

## Boundary

This composition does not prove the positive rescaled cell limit.  It also
does not provide the missing inverse-chart transport or global `G_q`
majorant; those remain separate gates.
