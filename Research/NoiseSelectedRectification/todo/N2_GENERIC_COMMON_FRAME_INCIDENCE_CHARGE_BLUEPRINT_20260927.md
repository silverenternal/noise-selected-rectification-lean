# Common-frame one-time incidence charge (2026-09-27)

Status: proved in `N2GenericCommonFrameIncidenceCharge20260927.lean`; focused
Lean and axiom checks passed. The purpose is a general physical measure bound after
a source-preserving matching-scale projection has already identified owner
incidence. It does not identify `G_q` with a likelihood coefficient.

## Geometric and analytic hypotheses

Work in one product normal/tangent frame `A × T` with zero section
`{a₀} × T`. Let open source sets `U_n` cover that zero section, and let
`C_n = disjointifyCover U_n` be the original least-index allocation. Let each
owner-incidence set `Z_n` lie on the zero section. Let the prior be a product
`μ_A ⊗ ν_T`, with finite/tight tangent measure. The normal measure must have
a verified small-ball bound

`μ_A(ball a₀ (κt)) ≤ D t^q`, `D ≥ 0`, for small positive `t`.

For Gaussian normal coordinates, the bound follows from a density ceiling
and Euclidean ball volume. For a non-product chart, a separate change-of-
variables/Jacobian domination is needed to transport this bound. Neither
that domination nor a common product frame follows from finite intrinsic
`G_q` alone.

`normal_ball_power_le_of_measure_domination` now formalizes the transfer:
if the actual normal marginal is bounded by `M` times a reference measure
whose balls have volume at most `V r^q`, then its balls have mass at most
`(M·V) r^q`. An application still must prove the measure domination from
the actual chart Jacobian; the lemma does not assume `G_q` supplies it.

## Proof atoms

1. Compact tangent core `K` is covered by finitely many open sources with a
   uniform normal thickness. Least-index disjointification absorbs that raw
   finite cover into an initial head of the **same** cells.
2. A later cell cannot intersect this initial normal tube. If it is within
   `κt` of a zero-section incidence point, its normal coordinate lies in
   `ball a₀ (κt)`; when `κt` is below the initial tube thickness, its tangent
   coordinate must lie outside `K`.
3. Thus the entire countable tail incidence union is contained in one
   rectangle `ball a₀ (κt) × Kᶜ`. Charge the rectangle once with the product
   measure. Tightness chooses `K` so its tangent factor is arbitrarily small.

The proved conclusion: for every `η>0`, some initial head and positive scale
give `prior.real(incidenceTube_N(t)) ≤ η t^q` for all sufficiently small
positive `t`. The scale may depend on the chosen head; this does **not**
construct a sequence `C_N→0` valid on one common positive scale. A second
proved theorem, `exists_eventual_gaussianTail_of_twoScaleVolumeCharge`,
shows directly that this two-scale quantifier still yields an eventual
rank-`q` Gaussian likelihood tail once the same-region sublevel bound is
available. It chooses the head before sending noise below that head's scale.

## Limitation

This theorem is a physical-coordinate/Jacobian *adapter*. It is applicable
when a common frame and its measure distortion are established for the same
canonical selected cells. It must not be treated as a consequence of the
`G_q` integrand or of formal zero-slice owner budgets alone. Repeated owner
labels are harmless because the physical incidence union is measured once.

The missing NSR-S instantiation is the common physical frame and the
Jacobian/density bound for the **actual selected** cells. Existing finite
`G_q` owner budgets are zero-slice weighted-Hausdorff statements; they do
not by themselves supply such an ambient volume distortion bound.
