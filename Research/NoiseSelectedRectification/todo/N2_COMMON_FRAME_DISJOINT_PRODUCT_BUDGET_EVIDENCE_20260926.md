# N2 common-frame disjoint product budget (2026-09-26)

`N2CommonFrameDisjointProductBudget20260926.lean` proves
`tsum_disjoint_curvedImage_gaussian_le_full_tangent_charge`. For countably many
measurable, pairwise-disjoint **full-dimensional** curved images `C_n` in one
normal × tangent frame, all lying over one tangent base `B`, the sum of their
normal-Gaussian × tangent-`G` integrals is bounded by the single full product
integral. The latter equals the normal Gaussian mass times `ε^rank ∫_B G`.
The tangent projections of different `C_n` may overlap; the proof reassembles
the integrals using disjointness in the product space before applying Fubini.
`tsum_disjoint_curvedImage_density_le_full_tangent_charge` additionally allows
each cell to carry its own nonnegative integrable density `F_n`, provided all
are pointwise bounded by this **same** product envelope on their respective
images. It proves summability of the actual cell integrals from the common
envelope and yields the same one-time bound.

This is a genuine alternative to a same-cell tangent-base/zero-section budget
when one common affine frame can be established. It does **not** prove that
the actual selected affine cell images use one global frame, that the whole
selected inverse-COV density has a common `G` envelope, or that the relevant
global `G` integral is finite. These are the next F-side geometric and
analytic instantiation gates. For nonlinear varying-frame cells, the lemma
cannot be applied without an additional common-coordinate transport.

Focused check from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2CommonFrameDisjointProductBudget20260926.lean
```

Passed. Both printed theorems use only `propext`, `Classical.choice`, and
`Quot.sound`.
