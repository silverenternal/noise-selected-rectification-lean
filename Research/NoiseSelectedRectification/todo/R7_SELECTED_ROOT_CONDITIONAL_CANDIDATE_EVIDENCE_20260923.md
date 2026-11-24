# R7 selected-root conditional-candidate evidence — 2026-09-23

Status: **proved as a probability-measure identity.**

`R7SelectedRootConditionalCandidateTV20260923.lean` proves, for every
positive finite raw selected-head mass,

```text
r7SelectedRootPhysicalCandidateMeasure L beta T n
  = (scalarPhysicalPosteriorMeasure L beta)[|r7SelectedRootPhysicalHead T n].
```

Thus the separately normalized raw-head candidate is not merely analogous to
conditioning: it is exactly the literal physical posterior conditional on the
literal head.  The proof first identifies the candidate with conditioning of
the raw measure, then cancels the strictly positive finite global posterior
normalizer.  At a positive critical root the positivity premise follows from
the existing critical-root head-mass theorem.  The module also proves the
candidate is a probability measure under the same mass premise.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R7SelectedRootConditionalCandidateTV20260923.lean
```

Printed axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.  Registered-tree replay passed with 9,730 jobs.

## Exact scope and remaining formal interface

The literal omitted-head posterior probability is already proved to tend to
zero along nonnegative critical roots.  Together with this conditional-law
identity, the standard probability statement is that conditioning a
probability law on a head differs from the original law by the omitted-head
mass in total variation (under the convention `sup_A |μ(A)-ν(A)|`).

Current Mathlib/search audit found no ready-made total-variation distance for
ordinary `Measure` probability laws that matches that convention; the
available `totalVariation` is for `SignedMeasure`, while the repository's
`physicalDensityTV` is a common-density `L¹` functional.  This module does
not silently identify either of those APIs with probability TV.  A future
atom may prove the setwise inequality directly or build the signed-measure
bridge, but it must state the convention and prove the conversion.
