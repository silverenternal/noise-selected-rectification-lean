# Actual fixed-pivot normal-frame and Gram continuity

Status: **proved on every fixed pivot-pattern cell**, including
rank-deficient cells. Cross-pivot continuity and nonlinear coarea remain
separate obligations.

Source: `P2FixedPivotNormalGramContinuity.lean`.
Blueprint: `todo/G2_FIXED_PIVOT_NORMAL_GRAM_CONTINUITY_BLUEPRINT_20260913.md`.
Log: `todo/G2_FIXED_PIVOT_NORMAL_GRAM_CONTINUITY_CHECK_20260913.log`.

## Proven bridge

For any C1 Euclidean map `f : R^d → R^m` and any fixed finite pattern `I`,
the existing, F-derived cell `normalPivotCell f I` determines exactly which
coordinates of the total Gram–Schmidt family vanish. Strong induction over
`Fin m` proves continuity of each unnormalized Gram–Schmidt vector on this
cell: inactive predecessor vectors are identically zero, while active ones
have nonzero norm, permitting continuous division in their projection terms.
Normalization then proves continuity of every actual
`borelOrthonormalNormalFrame` coordinate restricted to the same cell.

No continuous frame is supplied as a hypothesis. The frame is exactly the
one defined by the project's adjoint derivative and total Gram–Schmidt
construction. The result is relative continuity on a subtype/cell, not
ambient continuity of the global Borel selector.

Applying continuous `DF` to these vectors proves
`continuous_pivotDerivativeCoordinate`; taking inner products and the finite
matrix determinant proves `continuous_pivotDerivativeGram_det`.
The pre-existing exact identity
`normalGram_sq_eq_pivotDerivativeGram_det_on_cell` identifies the resulting
Gram determinant with the square of the actual intrinsic normal factor.
Its nonnegative square root gives the exported theorem:

```text
continuousOn_liveNormalGram_on_pivot:
  ContDiff R 1 f →
  ContinuousOn (fun x => normalGramFactor (submersionNormalRestriction f x))
    (normalPivotCell f I).
```

The name `submersionNormalRestriction` is the project's canonical
restriction to `ker DF`-orthogonal at every point; this theorem assumes no
surjectivity. The dimension is the fixed pivot cardinality on the cell,
by the existing pivot atlas theorem. No kernel-equality assumption appears.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2FixedPivotNormalGramContinuity.lean
```

Exit code: 0. Four `#print axioms` outputs, including the final live-Gram
continuity theorem, contain only `propext`, `Classical.choice`, and
`Quot.sound`. No `sorryAx` or extra axiom is present. `git diff --check`
passes.

## Remaining boundary

The finitely many pivot cells are a Borel partition, not an open cover.
Continuity relative to each cell cannot alone be glued into continuity on
an arbitrary fixed-rank stratum that crosses pivot boundaries. A local
independent raw-coordinate subset, or another compatible trivialization,
must still be constructed to address that edge. This file also proves no
normal-tube Jacobian, physical allocation, global `G_q` budget, or posterior
limit. Parent gate status is not promoted by this result.

## Actual NSR-S field endpoints

The same module now exports
`continuousOn_dataNormalGram_on_pivot` and
`continuousOn_reciprocal_dataNormalGram_on_pivot`. For an actual
`NSRSFibreSkeleton` and `HasCleanStratumCompatibility data`, these prove
continuity of `data.normalGram` and its inverse on
`normalPivotCell data.forward I`. The proof uses the C2 component of clean
compatibility to obtain C1 and the existing
`normalGram_eq_trueNormalGram` identity (which itself is the rank-selected
normal restriction identity). Reciprocal nonvanishing is derived from
`normalGramFactor_submersionNormalRestriction_pos`; it is not a hypothesis.

The updated focused check exits 0, and both additional `#print axioms`
outputs contain only the standard three logical axioms. These endpoint
results are still restricted to a fixed pivot cell; no cross-cell continuity
is asserted.
