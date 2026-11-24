# N1 fixed-pivot replacement selector Borel evidence (2026-09-25)

Scope: second-stage N1/G2 only.  QTDS, the rejected/transferred JMAA paper,
R4, and R7 are preceding-stage archives and contribute nothing to this
result.

## Checked module

`Research/NoiseSelectedRectification/N1FixedPivotReplacementSelectorBorel20260925.lean`

The module continues
`N1MovingCentreQuantitativeReplacementChart20260925.lean`.  It never uses
openness or measurability of the graph of Mathlib's pointwise selected IFT
sources.

It proves:

1. `measurableSet_injOn_movingBall_of_jointContinuous`: for a jointly
   continuous moving map `G(x,z)`, the centres where `G(x,·)` is injective on
   the moving radius-`r` ball form a Borel set.  Failure is represented by two
   literal collision witnesses.  Reciprocal separation thresholds and three
   compact exhaustions make it an `F_sigma` projection.
2. `measurableSet_fixedPivotReplacementInjectivityLayer`: specialization to
   the literal quantitative replacement chart on an existing
   `StratumPivotPiece`.
3. `measurableSet_fixedPivotFullReplacementCertificateLayer`: the exact
   `IsReciprocalGridQuantitativeReplacementOwnedCOVCell` layer is Borel.  The
   proof combines the new exact injectivity layer with the already proved
   fixed-pivot frozen-projection, determinant, and closed ownership layers.
4. `measurable_fixedPivotReplacementCertificateIndex`: the least valid
   reciprocal-grid replacement index is measurable.

## Exact remaining producer

The sole premise left by the final two results is

```lean
HasJointContinuousFixedPivotQuantitativeReplacementChart
  data hclean alpha I
```

which is definitionally

```lean
Continuous
  (fun p : StratumPivotPiece data alpha I × NSRSAmbient d =>
    quantitativeReplacementChart data hclean p.1.toStratum p.2)
```

This is a literal joint-regularity statement about the explicit canonical
formula.  It is not an atlas field, selected-source assumption, supplied
radius, or empty certificate wrapper.  Projection and determinant continuity
on the same fixed pivot piece are already conclusions.  The remaining work is
to express the full ambient-valued chart through the fixed pivot frame (or
otherwise prove this displayed continuity).  Pointwise C1 regularity with the
centre frozen does not by itself prove this joint statement.

Local compatibility and ownership create no further selector premise:
ownership is a closed fixed-ball layer, and on it slice recognition is exactly
the already Borel projected-compatibility layer.

## Focused verification

From the repository root:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1FixedPivotReplacementSelectorBorel20260925.lean
```

passed.  The printed trusted boundaries for the three main theorems are all:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx`.

