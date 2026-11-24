# G2 terminal two-scale schedule evidence (2026-09-12)

The blueprint is `P2_G2_TERMINAL_TWO_SCALE_SCHEDULE_BLUEPRINT.md`.  The
implementation is `TerminalTwoScaleSchedule.lean`; its variable-exponent
extension is `VariableGaussianAnnulusSchedule.lean`.

Focused check from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/TerminalTwoScaleSchedule.lean \
  -o /tmp/TerminalTwoScaleSchedule.olean
```

Result: exit code 0.  The file's explicit `#print axioms` output for
`terminalTwoScaleRadius_tendsto_atTop`,
`gap_mul_terminalTwoScaleRadius_tendsto_zero`, and
`planarGaussianFirstMomentTail_twoScale_tendsto_zero` is exactly
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

The same focused check on `VariableGaussianAnnulusSchedule.lean` exits 0; its
anti-exponent and variable-exponent tail declarations have the same three
trusted axioms.

The atom certifies only deterministic schedule asymptotics and the composed
planar Gaussian tail.  It leaves the G2-2 uniform physical-cell majorant and
the nonlinear coarea bridge open, so G2-2 remains `in_progress`.
