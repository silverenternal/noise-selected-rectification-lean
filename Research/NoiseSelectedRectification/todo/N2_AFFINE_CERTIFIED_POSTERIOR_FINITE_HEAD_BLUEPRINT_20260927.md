# Affine certified posterior finite-head BL approximation (2026-09-27)

**State:** proved for the posterior restriction to the finite head. Focused Lean
and axiom checks passed on 2026-09-27. The optional normalized-head probability
law is not part of the proved theorem.

## Exact target and same-allocation boundary

Use the existential `AffineCertifiedBallProvenance P` from
`N2AffineCertifiedBallProvenanceConstructor20260927`, and for each `N` set
`H_N = ⋃ i ∈ Finset.range N, P.allocation.anchored.ambientCell i`.
The ambient cells are the actual certified cells; no canonical selected
allocation is substituted.

For every `δ > 0`, prove there is one `N` and an eventual positive-noise
neighbourhood such that **simultaneously for every** unit bounded-Lipschitz
test `f`, the full actual posterior integral differs by `< δ` from the
integral over the restriction of that same posterior to `H_N`. If the head
mass is positive, also bound the discrepancy from the probability law
obtained by normalizing the head restriction, with the same `N` and eventual
neighbourhood.

## Predecessors and atoms

1. `exists_affineCertifiedAllocation_actualFiniteHead` supplies an actual
   finite-head evidence error on one certified allocation. Its proof uses
   ball frontier trace, actual fixed-cell limits, physical coefficient
   conservation and full-evidence limit `1`.
2. Pairwise disjointness and measurability of the same certified ambient
   cells give exact `∫_{H_N} likelihood = ∑_{i<N} ∫_{cell_i} likelihood`.
3. Nonnegativity and `integral_add_compl` identify the full-minus-head
   evidence with the actual complement integral. This is the needed exact
   head/complement identity.
4. The full evidence limit `1` at scale `epsilon` gives an eventual floor
   `fullEvidence/epsilon > 1/2`. Dividing the finite-head error by that floor
   gives a uniform bound on posterior mass of `H_Nᶜ`.
5. For `|f|≤1`, the omitted integral is bounded by that posterior mass;
   no Lipschitz estimate is needed beyond the unit-BL class inclusion.
   Normalizing the head adds at most one further complement-mass error.

## Result and verification

`N3AffineCertifiedPosteriorFiniteHeadBL20260927.lean` proves
`exists_affineCertifiedAllocation_eventual_uniformBL_head` with quantifiers
`∃ A, ∀ eta > 0, ∃ N, ∀ᶠ epsilon, ∀ test`. Its exact decomposition and
posterior-mass lemmas use only `A.anchored.ambientCell`; no selected canonical
cell consumer is used. `lake env lean` passes for this file. The four audited
declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Failure gate

Evidence head convergence without exact disjoint same-allocation reassembly
does not identify the posterior complement. The denominator floor is required
before dividing by full evidence. A pointwise test-dependent head does not
give a uniform unit-BL conclusion; `N` and the eventual set must be chosen
from the mass error before introducing the test. The theorem is affine and
existential in the ball-provenance allocation, not a generic NSR-S BL limit.
