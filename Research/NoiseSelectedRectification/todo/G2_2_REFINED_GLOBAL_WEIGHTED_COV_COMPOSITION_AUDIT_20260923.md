# G2-2 refined global weighted COV composition — audit (2026-09-23)

## Registered object

`G2_2RefinedGlobalWeightedCOVComposition20260923.lean` proves
`lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_global_weighted_COV`.
For a refined inverse-COV cell `cell`, it identifies actual physical Gaussian
likelihood mass with a canonical normal×tangent product integral.

It composes (i) the actual local refined inverse-COV physical-to-Euclidean
identity, (ii) the literal source-preimage equality
`e ⁻¹' (chart '' cell) = (WithLp.ofLp ∘ e) ⁻¹' canonicalOwnedCoordinateSubcell`,
and (iii) restriction of a global weighted pushforward to that preimage.

## Explicit remaining obligations

The theorem requires rather than derives measurable `J` and `productWeight`,
measurable source/product cells, the global equality
`Measure.map (WithLp.ofLp ∘ e) (volume.withDensity J) = normalMeasure.prod tangentMeasure`,
and the on-cell equality of the inverse-COV determinant-weighted Gaussian
integrand with `J w * productWeight ((WithLp.ofLp ∘ e) w)`.  It also retains
all refined C¹ inverse-COV, source/window, and integrability premises.

Thus it replaces the old restricted-unweighted pushforward hypothesis with an
explicit global weighted COV/Radon--Nikodym certificate.  It does not produce
that certificate, identify `J`, choose the product measures, establish
normal×tangent Fubini/disintegration, or make the canonical Borel child a
product rectangle.

## Disposition and focused validation

No unconditional NSR-S physical mass, normal-tube/slice-charge, or tail result
follows; G2-2 remains `in_progress`.

- focused source compile passed;
- registered module build passed: 8,788 jobs;
- axiom report: only `propext`, `Classical.choice`, `Quot.sound`;
- focused source scan has no `sorry`/`sorryAx` and `git diff --check` passed.

No global `FlowAArchitectureProofs` replay, trusted-boundary replay,
source-boundary script, or coverage snapshot is claimed.
