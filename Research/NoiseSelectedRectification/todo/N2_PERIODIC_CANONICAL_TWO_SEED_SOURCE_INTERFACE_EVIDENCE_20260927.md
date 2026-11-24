# Two-seed source-selection interface for the original allocation

`N2PeriodicCanonicalRootTwoOrbitSourceInterface20260927.lean` defines the
literal chosen root source `rootChosenIFTSource n` and the minimal additional
property needed to make the selected strict-IFT domains periodic along the
two integer root orbits. The property is explicit inclusion of the translated
even seed source into each even chosen source and likewise for the odd seed.

Under this hypothesis, the two pointwise positive radii at roots 0 and 1
combine to a single radius contained in every literal chosen root source.
The proof uses exact Euclidean translation of balls and the parity split of
integers. It therefore supplies the missing source-selection interface for
the original allocation without replacing `Classical.choose` or asserting
that Mathlib's choice satisfies it.

Focused check: `lake env lean
Research/NoiseSelectedRectification/N2PeriodicCanonicalRootTwoOrbitSourceInterface20260927.lean`
passes; the two theorem axiom prints contain only `propext`,
`Classical.choice`, and `Quot.sound`.
