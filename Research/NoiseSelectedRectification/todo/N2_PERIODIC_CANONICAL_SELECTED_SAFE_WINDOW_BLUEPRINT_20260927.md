# Actual periodic canonical selected-cell safe-window caller (2026-09-27)

The least reciprocal-grid source of an original selected cell is the literal
Euclidean ball about its stratum base with radius `r_n=1/(k_n+1)`.  For a
sheet-labelled base `(s₀,0)`, show that **if** `r_n≤1/8` and
`r_n≤1/(4π)`, every physical point of that same original selected cell lies
in the proven F-side normal window.  Pull the scalar
`prior(s,h)/D_live ≤ 2 prior(s,0)/D_zero` inequality to the cell without
reallocating it.

An explicit sufficient condition is `k_n≥15`: because `π<4`, its actual
radius is at most `1/16`, below both window thresholds. This is a checkable
**lower** bound on the least valid grid index, not an inferred property of
all cells.

This is a conditional full-cell caller.  The selected index is the *least*
valid reciprocal-grid index. The monotonicity theorem for the canonical COV
certificate allows smaller **alternative** balls, but does not shrink the
original ball or prove `k_n` large. A uniform complete certificate bounds
`k_n` from **above**, hence the original radius from **below**, the wrong
direction for the safe-window premise. Any proof that applies the factor-two
bound to all original canonical sheet cells must establish an independent
source-image window or a different globally valid distortion estimate.
