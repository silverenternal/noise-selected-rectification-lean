# G1-2 countable measurable physical-section gluing evidence (2026-09-21)

`G1_2CountableMeasurableSectionGluing20260921.lean` supplies the missing **assembly** step, under explicit local inputs.  For a countable pairwise-disjoint Borel ambient allocation, its first-hit owner index is measurable.  If each indexed allocated piece already has a measurable local map into one physical-base type, `measurable_gluedSection` proves that choosing the local map at the first-hit index is measurable on the allocated union.  `gluedSection_satisfies_of_local` transports a pointwise local graph relation to that global section.

This does not construct any local NSR-S inverse-chart section, prove normal-window compatibility, show an allocated zero-fibre restriction lies in a chart image, or produce a summable quantitative charge.  The finite trivial-sigma-algebra selector countermodel remains applicable to the weaker data of cell and owner-index measurability alone.  Thus this is a conditional measurable-gluing interface; G1-2 and G2-1 remain `in_progress`.

Verification: `lake env lean Research/NoiseSelectedRectification/G1_2CountableMeasurableSectionGluing20260921.lean` completed successfully.  Its printed axiom closure is limited to standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and contains no `sorryAx`.
