# R7 uniform-tail Lean automation replay (2026-09-16)

## Scope

This is a local, reproducible theorem-discovery check for the active R7
uniform-tail bottleneck.  It follows the project workflow in
`LEAN_AUTOMATION_DISCOVERY_20260913.md`: expose the exact literal integrand
and hypotheses first; use proof search only to find a candidate; replace that
candidate with an explicit stable term; then kernel-check and inspect axioms.
It does not claim that automation discovered the tail estimate, the
exponential integral, or any new mathematical theorem.

## Target and result

The target was the already meaningful R7 statement

```lean
(∫ t in Ioi T, criticalActualIntegrand L t) ≤ 4
```

under `hT : 1 ≤ T` and the literal critical root equation.  Running

```sh
lake env lean Research/NoiseSelectedRectification/R7LeanAutomationTailDiscovery.lean
```

made Mathlib's local `exact?` search return:

```text
Try this:
  [apply] exact criticalActualIntegrand_tail_setIntegral_le_four hT rootT
```

The output is preserved in
`LEAN_AUTOMATION_R7_TAIL_DISCOVERY_CHECK_20260916.log`.

`R7LeanAutomationTailDiscovery.lean` records both the live search probe and
an explicit replay of that candidate.  It also records the `ring`-checked
normal form used in the tail's reduction to Mathlib's exponential-integral
interface:

```lean
-(t - T) / 4 = T / 4 + (-((1 : ℝ) / 4) * t
```

## Verification and limit

The command exited successfully.  All three declarations report only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, extra axiom, or
unverified external model is used.  The search is deliberately restricted to
the current import environment.  It validates a reusable workflow for
locating a completed R7 atom; it does not discharge unresolved R7 manuscript
bridges or upgrade project status.
