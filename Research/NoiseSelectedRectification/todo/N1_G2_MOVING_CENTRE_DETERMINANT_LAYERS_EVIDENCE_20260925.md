# Second-stage N1/G2 moving-centre determinant layers evidence (2026-09-25)

## Lean atom

- `Research/NoiseSelectedRectification/P2NSRSMovingCentreDeterminantLayers20260925.lean`

This atom continues the full reciprocal-grid COV validity-layer audit.  It
uses the current canonical chart and C²/F-side structures only.  It adds no
atlas, external radius, or independently supplied determinant.

## Joint scalar primitive

`canonicalLocalCOVDeterminant` exposes the existing canonical local-chart
determinant as an ordinary scalar field

```text
(stratum centre, ambient point) → ℝ.
```

`HasJointContinuousCanonicalLocalCOVDeterminant` is the exact typed primitive
needed to control the determinant layers as the centre moves.  Current APIs
prove continuity in the ambient point after fixing the centre; they do not
prove this joint statement across the dependent rank-selected
ambientization, especially across rank changes.

## Lower-bound layer

`isClosed_forall_mem_ball_abs_ge_of_jointContinuous` is a general theorem:
under joint continuity, centres satisfying a universal absolute lower bound
on a moving fixed-radius ball form a closed set.  Failure is witnessed by
strict inequalities in a product-open set, and its first-coordinate
projection is open.

`isClosed_fixedGridDeterminantLowerLayer_of_jointContinuous` applies this to
the genuine canonical COV determinant.  Thus the determinant lower-bound
clause is closed, and hence Borel, from the single joint-continuity primitive.

## Strict oscillation layer

For the strict universal condition `|J(x,z)-J(x,x)| < 1`:

- `measurableSet_fixedGridDeterminantOscillationFailureRelation_of_jointContinuous`
  proves that its product witness relation is Borel under joint continuity;
- `fixedGridDeterminantOscillationLayer_eq_compl_projection_failure` proves
  that the validity layer is exactly the complement of the first-coordinate
  projection of this relation;
- `measurableSet_fixedGridDeterminantOscillationLayer_iff_projection_failure`
  records the exact remaining descriptive-set condition.

The distinction from the lower layer is real: oscillation failure contains
the non-strict inequality `1 ≤ |...|`, so its witness relation is an
open/closed intersection rather than open.  The new generic theorem
`measurableSet_exists_mem_ball_abs_sub_ge_of_jointContinuous` supplies the
needed compact exhaustion in every proper metric witness space.  It exhausts
the moving open ball by closed inner balls and the ambient space by compact
closed balls; every restricted projection is closed, and the full projection
is `Fσ`.

`measurableSet_projection_fixedGridDeterminantOscillationFailure_of_jointContinuous`
instantiates this theorem for the finite-dimensional Euclidean ambient.
Consequently
`measurableSet_fixedGridDeterminantOscillationLayer_of_jointContinuous`
proves the strict oscillation layer Borel from joint determinant continuity
alone.

## Reconnection to the full analytic core

`IsFixedGridSourceSliceCore` contains exactly the two non-determinant moving
clauses: chart-source inclusion and zero-slice recognition.

`isFixedGridAnalyticCOVCore_iff_sourceSlice_lower_oscillation` proves the
previous four-clause analytic core is precisely:

```text
source/slice core ∧ determinant lower layer ∧ determinant oscillation layer.
```

`measurableSet_fixedGridAnalyticCOVCore_of_jointContinuous` reassembles Borelness from joint determinant continuity and a Borel source/slice core; properness of the Euclidean ambient now discharges the oscillation projection internally.

The exact remaining obstruction is therefore reduced to:

1. joint continuity, or an adequate joint regularity substitute, for the canonical determinant field across moving centres and rank changes;
2. Borelness of the moving chart-source and zero-slice core.

The strict-oscillation projection is no longer an open obligation.

## Focused replay

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSMovingCentreDeterminantLayers20260925.lean
```

Result: exit code `0`.  All printed theorems report only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.  No registry,
ledger, backlog, lakefile, or trusted-boundary file was changed.
