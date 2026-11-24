# Periodic-profile weighted physical posterior: first variation

Date: 2026-09-27. Status: **proved for the stated observable class**; not a
generic canonical selected-cell or ambient total-variation theorem.

## Exact result and proof graph

`N3ProfileWeightedPhysicalTwoTerm20260927.lean` defines the **actual whole-plane
Gaussian-prior numerator** `physicalWeightedNumerator`. For every
`PeriodicSimpleRootProfile` and continuous `test : ℝ × ℝ → ℝ` with `‖test‖≤1`,
assume a continuous bounded normal derivative trace `df(s)`, a global bound
`|test(s,h)-test(s,0)|≤D|h|`, and `HasDerivAt` in `h` at zero for every `s`.
`physicalWeightedNumerator_twoTerm` proves

`(N_f(ε) - ε L_f - ε² B_f)/ε² → 0`,

where `L_f` is the Gaussian weighted sheet integral and `B_f` is the actual
summable physical-root coefficient series `∑ a_i f(root_i,1)`. The genuine
posterior theorem `profileClassPhysicalPosterior_firstVariation` then proves

`(E_ε[f] - L_f/L)/ε → B_f/L - A L_f/L²`,

using the already proved positive full evidence two-term expansion. The
specialization `profileClassPhysicalPosterior_tangential_firstVariation`
requires only bounded continuity of `φ(s)` and yields the signed tangential
first correction `L⁻¹(∑ a_i δ_{root_i} - A ρ_g(s) ds)` on bounded continuous
tests. These are actual Gaussian posterior statements, not proxy ratios.

The proof reuses the genuine weighted moving-sheet difference quotient and
automatic integrability from
`N3ProfileWeightedSheetDifferenceQuotient20260927.lean` and
`N3ProfileWeightedSheetAutomaticIntegrability20260927.lean`. The weighted
root-box countable DCT uses the **same profile-derived common-radius physical
allocation**, and the cemetery term is bounded by the genuine exponentially
small unweighted mass. Both formal first-variation summands on the sheet are
odd in the rescaled normal variable, so its ε² coefficient vanishes. The
positive evidence ratio is handled by
`N3GenericPosteriorFirstVariationAlgebra20260927.lean`.

## Validation and scope

Focused `lake env lean` passed for the new file. Its three main declarations
print only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The module
is registered in `lakefile.lean`; the post-registration complete `lake build`
passed 10,451 jobs and `scripts/check_nsr_trusted_boundary.sh` passed. The
result is written in
`manuscript/second_stage_periodic/profile_class_core.tex` with the same
observable conditions. There is no claim that the explicit physical root
boxes coincide with the opaque canonical selected cells. The limit against
bounded continuous tangential tests is a signed weak correction, not total
variation convergence of the continuous posterior to atoms.

`N3ProfileRootUnionPositiveMass20260927.lean` separately proves the genuine
root-union weighted mass is strictly positive for every `ρ>0` and `ε>0`:
the union contains a nonempty open box and the Gaussian likelihood density
is everywhere positive. This validates the finite-noise conditional-law
interpretation used in the manuscript, beyond the eventual positivity needed
for its asymptotic theorem.
