# G3 finite-noise observable composition blueprint (2026-09-13)

## Scope
Provide a small, kernel-checkable composition atom for the finite-noise normalized observable already established in `P3FiniteNoiseEnergyDomination`. Given its derivative at a time point, an affine post-processing `a * P + b` has the expected derivative and continuity. This is conditional and does not assert any global-in-time or zero-noise limit.

## Deliverables
- `P3FiniteNoiseObservableComposition.lean`
- focused Lean check log and evidence note.

## Acceptance
The theorem must compile with no `sorry`, and `#print axioms` must contain only the project's standard trusted axioms. Record that this atom does not discharge G3 global PDE obligations.
