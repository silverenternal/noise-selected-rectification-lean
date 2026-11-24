# R7 raw-measure domination attempt — retraction (2026-09-23)

An attempted theorem claiming the scalar raw posterior measure is dominated by
the Gaussian prior was found, on `.olean` axiom inspection, to depend on
`sorryAx`.  It was removed from
`R7ScalarPhysicalPosteriorObjects20260923.lean` before registration evidence
or any gate disposition relied on it.

The focused registered rebuild subsequently completed successfully at 8,768
jobs.  Its printed declarations for the retained physical-object theorems
contain only `propext`, `Classical.choice`, and `Quot.sound`; no retained
export depends on `sorryAx`.

The pointwise likelihood bound remains a plausible route to finite mass, but
it is not currently a registered theorem.  Finite mass, raw-measure
normalization, and the Fubini equality to `scalarPhysicalIteratedNormalizer`
remain open.  This document supersedes any conversational statement that
claimed these consequences had been proved.


## Current reproducible boundary

`scalarPhysicalLikelihoodWeight_le_one` was separately printed and rebuilt on
the registered target; its axiom closure is standard Lean only.  The attempted
lift through `withDensity_mono` is not retained: its earlier compiled closure
contained `sorryAx`, so its apparent measure domination is not evidence.  A
replacement proof must avoid that path or complete it under a clean focused
build before any finite-mass theorem is registered.


## Subtask status

**blocked (finite-mass implementation path).** Three consecutive focused
attempts to lift the checked pointwise likelihood bound to a finite
`withDensity` measure either produced an untrusted closure (removed) or failed
on the current Mathlib `ENNReal.toReal` API.  No source theorem claims finite
mass.  The next resumption must begin with a library-level minimal example for
the required `toReal` measurability and finite-integral lemma, then reattempt
the R7 instantiation.
