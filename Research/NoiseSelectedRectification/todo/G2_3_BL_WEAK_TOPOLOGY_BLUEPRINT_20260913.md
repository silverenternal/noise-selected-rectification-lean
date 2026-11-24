# G2-3 unit-BL tests to weak probability topology (2026-09-13)

## Target and scope

Prove that the project's `BoundedLipschitzConverges` for a family of probability
measures implies convergence in Mathlib's `ProbabilityMeasure` weak topology.
This discharges a topology interpretation interface only. It does not construct
the general NSR-S limit, local limits, a `G_q` tail budget, or an evidence floor.

## Proof route

1. Package each bounded Lipschitz real function as a bounded continuous function.
2. Divide it by a positive scalar larger than both its supremum norm and its
   Lipschitz constant; prove the result is a unit bounded one-Lipschitz test.
3. Apply the project BL convergence hypothesis and multiply integrals by that
   scalar to recover convergence for the original test.
4. Apply Mathlib's `tendsto_iff_forall_lipschitz_integral_tendsto`.

The noise filter is the existing `nhdsWithin 0 (Ioi 0)`; its countably generated
instance discharges the Portmanteau filter requirement. Probability hypotheses
are explicit in the type of each law. No compactness or tightness hypothesis
is silently introduced.

## Validation

Focused Lean check of `P2BoundedLipschitzWeakTopology.lean`, including
`#print axioms` for both the scaling lemma and weak-topology theorem.
