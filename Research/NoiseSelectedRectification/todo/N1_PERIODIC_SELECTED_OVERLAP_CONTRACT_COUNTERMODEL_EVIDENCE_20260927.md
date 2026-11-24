# N1: pointwise selected-source overlap is not a uniformity theorem

The new Lean file `N1PeriodicSelectedOverlapContractCountermodel20260927.lean`
tests the precise proposed shortcut after
`N1PeriodicSelectedTransportOverlap20260927.lean`: intersect a uniformly
transported base witness with each independently chosen translated witness,
then try to promote the positive pointwise overlap radii to one common radius.

The identity map has a strict derivative at every two-shifted centre, and the
shrinking sources `shrinkingPeriodicSource n` are open, contain those centres,
and satisfy the full `ApproximatesLinearOn` predicate. The fixed radius-one
transported base source overlaps every such source in a positive-radius ball.
The overlap family nevertheless admits no common positive inner radius. The
theorem `identity_witness_contract_and_overlap_do_not_force_uniform_radius`
proves all these assertions together, so the pointwise-overlap theorem cannot
by itself close the N1 infinite-orbit certificate.

The file also gives a version using the **actual periodic strict-IFT data**:
`actual_periodic_shrunk_witnesses_overlap_transported_base_source` proves
that every nonnegative translate of the literal selected base source
overlaps a valid, deliberately shrunk approximation witness for the actual
periodic chart. `actual_periodic_admissible_overlap_has_no_uniform_radius`
proves that these overlaps have no common positive radius. This sharpens the
identity model by keeping the real periodic product chart and its real
approximation predicate, while retaining the explicit distinction between
admissible witnesses and Mathlib's independently chosen source.

This countermodel concerns **admissible source witnesses**. It does not say
that Mathlib's literal `Classical.choose` neighborhood for the actual periodic
chart shrinks, nor does it disprove the desired uniform-radius proposition for
that specific neighborhood. A valid bridge still needs one of the following:

1. Prove a common inner-ball lower bound directly for the literal chosen
   sources along the full orbit, perhaps by unfolding the actual choice
   implementation and checking its periodic dependence.
2. Replace the selected-source canonical cells throughout their downstream
   users with a translation-equivariant explicit strict-IFT chart/source,
   and prove the corresponding measurable coverage and change-of-variables
   certificates. Transporting an alternative witness alone is insufficient.

Verification: from the repository root, run
`lake env lean Research/NoiseSelectedRectification/N1PeriodicSelectedOverlapContractCountermodel20260927.lean`.
All four printed axiom lists contain only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorry` or custom axiom is used.
