# R7 physical escape probability certificates — 03 semantic audit

The two certified real densities are copied literally from
`escapeDensityTV_le_physicalDensityTV`.  Both use the same reference measure
`escapePositiveReference.withDensity (escapeSquareLogDensity A)`, the same
escape scale `A`, and the same `escapeInverseDensity` and
`taggedNormalMarginal` maps.

For the full density, the checked equality
`escapeProjected_physicalPosterior_eq_escapeInverseDensity` identifies the
ENNReal density measure with the pushforward of
`scalarPhysicalPosteriorMeasure L beta`.  Its unit mass is the existing
`scalarPhysicalPosteriorMeasure_univ` theorem.

For the selected density, the checked equality
`escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity` uses the
same positive-head hypothesis as the L1 interface and identifies the ENNReal
density measure with the pushforward of
`r7SelectedRootPhysicalCandidateMeasure L beta T n`.  The existing
`r7SelectedRootPhysicalCandidateMeasure_isProbabilityMeasure` theorem supplies
its probability property.

Both pushforwards use the same measurable composite
`escapeMap A ∘ r7PhysicalToTaggedMap L beta`.  The passage to `toReal` is not
pointwise assumed finite: unit `lintegral` first proves almost-everywhere
finiteness, which then gives integrability and the real integral-one identity.
The final `realDensityMeasure` objects are exactly those required by the
fixed-reference signed-variation bridge.

This proves probability-density and probability-measure legitimacy only.  It
does not identify half signed variation with a measurable-event supremum and
does not claim conventional setwise TV or Scheffé convergence.
