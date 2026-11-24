# R7 target normal-window measure exhaustion — evidence (2026-09-23)

## Scope

This atom fixes one explicit raw target measure,
`r7TargetJointMeasure L beta Set.univ`, and proves setwise continuity from
below for its restrictions to the target-coordinate windows
`ℝ × [-n,n]`.  It does **not** state convergence of physical posterior laws,
total variation, a changing-density limit, or any submission claim.

## Checked Lean artifact

`R7TargetNormalWindowMeasureExhaustion20260923.lean` proves:

- `r7TargetJointMeasure_normalWindowNat_eq_restrict_univ`: the target density
  carrying the finite normal window `[-n,n]` equals the restriction of the
  `J = univ` target density to `ℝ × [-n,n]`.
- `tendsto_r7TargetJointMeasure_normalWindowNat_apply`: for every Borel event
  `s`, the finite-window target measures converge on `s` to the explicit
  `J = univ` target measure.

The proof establishes the target-space window monotonicity and union directly,
then applies `MeasureTheory.tendsto_measure_iUnion_atTop` to the restriction
of the fixed target measure to `s`.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7TargetNormalWindowMeasureExhaustion20260923.lean
```

Passed on 2026-09-23.  The emitted axiom reports for both public theorems are
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; neither
contains `sorryAx`.

## Boundary

The result is exact setwise convergence only for this one named raw target
measure and Borel events.  Any identification with the physical posterior,
any coordinate-law statement beyond these normal windows, and any TV/tail
rate still needs its own proof.
