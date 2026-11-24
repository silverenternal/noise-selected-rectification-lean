# R7 critical selected escape-scale interface — blueprint

**Stage:** 02 coordinate/reference alignment.  
**Status:** passed as a scoped physical escape-density interface.

## Lean-facing node

For a supplied nonnegative sequence `T : ℕ → ℝ` satisfying
`scalarLogTailPhase 1 n (1 / 2) (T n) = 0`, prove for each `n` the exact
escape projection identity for the separately normalized physical selected
candidate at cutoff `n + 1`, using the scale
`criticalManuscriptEscapeScale (T (n + 1))`.

The conclusion is the existing physical selected-candidate escape-density
identity specialized to `L = n + 1`, `beta = 1 / 2`, and that named scale.
It has no limit quantifier and no total-variation terminology.

## Predecessors and proof skeleton

1. `critical_root_raw_head_mass_pos_succ` supplies positivity of the literal
   raw selected-head mass at `n + 1`.
2. `criticalManuscriptEscapeScale_pos_succ` supplies positivity of the named
   manuscript escape scale at the same cutoff.
3. Apply
   `escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity` with
   those two premises.

## Failure gate and scope

The successor shift is necessary: the root at cutoff zero can equal zero, so
neither positive premise is available at index zero.  This node is an
interface instantiation only.  It does not prove root existence, a
full-posterior comparison, a conventional manuscript-reference alignment,
setwise TV, Scheffé, or a uniform/any asymptotic limit.
