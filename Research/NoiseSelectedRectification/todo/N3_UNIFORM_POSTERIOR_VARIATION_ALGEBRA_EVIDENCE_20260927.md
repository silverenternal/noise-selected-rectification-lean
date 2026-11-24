# N3: uniform posterior first-variation normalization algebra

Lean file: `N3UniformPosteriorVariationAlgebra20260927.lean`.

`posterior_firstVariation_error_identity` gives the exact error when the
posterior quotient is compared with its candidate first correction. Its
right side has precisely three terms: the numerator's second-order
remainder, the scalar evidence remainder, and the deviation of
`evidence ε / ε` from its limit. `posterior_firstVariation_error_bound`
turns shared bounds on those terms and on the two test coefficients into
one bound independent of the test index.

`posterior_firstVariation_uniform_of_uniform_twoTerm` then proves a genuine
**uniform** first posterior correction for an arbitrary test-index type:
for every positive tolerance, the same sufficiently small-noise range
works for all indices. It requires a single vanishing numerical function
`δ ε` bounding the numerator's second-order remainder for every test, plus
the corresponding evidence remainder, first-order evidence limit, and
uniform bounds on the two numerator coefficients. These are explicit
hypotheses, not hidden inside a typeclass or a custom axiom.

This is normalization middleware. It does **not** prove the required
uniform numerator remainder for the actual profile posterior. The proven
moving-sheet `L¹` variation supplies its sheet/tangential piece, but the
root boxes and cemetery have not been combined into the quantified
all-tests premise. It also cannot imply uniformity over every bounded
continuous tangential test if a separate atomic/atomless TV obstruction
applies; a bounded-Lipschitz or another restricted class needs its own
producer theorem.

Focused check:
`lake env lean Research/NoiseSelectedRectification/N3UniformPosteriorVariationAlgebra20260927.lean`
passed. All three printed axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorry` or added axiom is used.
