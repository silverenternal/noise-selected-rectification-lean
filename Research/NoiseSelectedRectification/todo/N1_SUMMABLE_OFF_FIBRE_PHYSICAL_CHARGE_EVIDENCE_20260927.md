# N1 same-allocation physical charge assembly: checked evidence (2026-09-27)

The focused command

```sh
lake env lean Research/NoiseSelectedRectification/N1SummableOffFibrePhysicalCharge20260927.lean
```

passed. All five exported theorem axiom closures contain only the permitted
`propext`, `Classical.choice`, and `Quot.sound`.

`exists_uniform_tail_of_summable_cell_charge` assumes measurable pairwise
disjoint cells, an integrable actual likelihood at each positive noise
scale, a summable real coefficient `K`, and **for every cell and every
positive ε** the inequality `∫cell f_ε ≤ K_n ε^q`. It concludes that, for
any `η>0`, one initial-index tail has normalized integral below `η` at
every `ε>0`. Its proof uses Mathlib's exact `hasSum_integral_iUnion` on the
same cells and convergence of summable-series tails.

`exists_uniform_actualSelected_tail_of_summable_physical_charge` applies
that theorem to the literal `nearLevelCanonicalAllocatedCell` allocation
and `residualGaussianLikelihood`. Cell measurability, pairwise disjointness,
and likelihood integrability are discharged from existing NSR-S modules.
The only remaining caller premise is the summable whole-cell physical charge
above. No selected zero-section `G_q` theorem is passed off as that premise.

The same module now also proves
`summable_restricted_tangent_charges`, its common-multiplier version, and
`exists_uniform_actualSelected_tail_of_common_tangent_envelope`. Here the
summability is **derived** from a common integrable tangent density and
pairwise disjoint measurable tangent bases; it is not itself assumed by the
last theorem. That theorem still assumes the whole-cell off-fibre estimate
with coefficient `D∫_{B_n}G`. Its shared frame, disjoint tangent bases, and
local estimate are not supplied by the generic selected-cell geometry.
Focused Lean was rerun after these additions and all five exported theorems
print only the three permitted axioms.

This is an assembly/sufficient-condition result, not a generic nonlinear
coarea producer. `N1_GENERIC_PHYSICAL_COAREA` remains blocked until the
F-side coefficients and their summability are derived.
