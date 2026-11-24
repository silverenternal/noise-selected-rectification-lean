# Chosen-source orbit transport remains an open N2 interface

**State: blocked / conditional interface (2026-09-27).**

The original periodic canonical allocation uses the fixed `Classical.choose`
strict-IFT source attached to each integer isolated root.  The registered
module `N2PeriodicCanonicalRootTwoOrbitSourceInterface20260927.lean` proves a
minimal sufficient interface: if the chosen even and odd seed sources contain
the corresponding two-shift translates, then one positive radius lies in every
chosen root source.  This preserves the literal canonical allocation and
reduces the nonescape question to two explicit source-inclusion premises.

Those inclusions are not consequences of periodicity in the current API.
`N1PeriodicActualIFTChoiceUndertermination20260927` and the associated
shrinking-source analysis show that pointwise strict-IFT openness does not
provide naturality of the independently selected `Classical.choose` sources.
`N1PeriodicChosenIFTSourceNonescapeObstruction20260927` proves the converse
necessary direction: canonical nonescape would force a common positive source
radius (equivalently a common finite ceiling on the actual least-grid indices),
but it does not establish that radius for the fixed choices.

Consequently this is an explicit **blocked caller interface**, not a failed
theorem and not evidence that canonical nonescape is false.  Any theorem using
the original selected cells must retain `HasCanonicalNearLevelNonescape` or
discharge this source-orbit transport premise.  Replacement/equivariant atlases
do not discharge the fixed-choice premise.

Evidence:

- `todo/N2_PERIODIC_CANONICAL_TWO_SEED_SOURCE_INTERFACE_EVIDENCE_20260927.md`
- `todo/N1_PERIODIC_ACTUAL_IFT_ORBIT_WITNESS_EVIDENCE_20260927.md`
- `todo/N1_PERIODIC_ACTUAL_IFT_CHOICE_UNDERTERMINATION_EVIDENCE_20260927.md`
- `todo/N1_PERIODIC_CHOSEN_IFT_SOURCE_NONESCAPE_OBSTRUCTION_EVIDENCE_20260927.md`
- `todo/N2_PERIODIC_ORIGINAL_ROOT_VERTICAL_HOLE_EVIDENCE_20260927.md`
- `todo/N2_PERIODIC_CANONICAL_SHEET_SOURCE_PHASE_COVERAGE_EVIDENCE_20260927.md`

The focused Lean source check and standard trusted-boundary inspection for the
two-seed interface pass; no axiom or `sorry` is introduced by this ledger item.
