# Fixed-root rare posterior rate: checked evidence (2026-09-27)

`N2ProfileClassSingleRootRarePosterior20260927.lean` passes

```sh
lake env lean Research/NoiseSelectedRectification/N2ProfileClassSingleRootRarePosterior20260927.lean
```

The four printed main declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

`profileClassPhysicalRootBoxMass_secondOrder_tendsto` proves that each
fixed **literal physical root box** has normalized actual Gaussian-prior
mass tending to its root-specific `isolatedCellCoefficient`. Its premises
are the common positive radius, `ρ<δ`, `ρ≤1/2`, positive coercivity constant,
and the profile's uniform root coercivity estimate.

`profileClassPosteriorRootBox_div_epsilon_tendsto` divides that fixed-box
limit by the **complete** evidence's positive first coefficient. Its Bayes
probability is defined from the literal root-box numerator and full-plane
denominator; `profileClassPosteriorRootBoxProbability_bayes` verifies the
normalized-mass ratio, and eventual positivity of the full evidence is
inherited from the unconditional two-term theorem.

`exists_common_radius_rootUnion_and_eachRoot_rareRate` chooses one `ρ` from
`exists_common_root_box_radius` and proves simultaneously

```
Π_{g,ε}(root union)/ε → (∑_i a_i)/L_g,
∀ i, Π_{g,ε}(C_i)/ε → a_i/L_g.
```

The union part reuses the exact physical union COV and dominated series at
that same `ρ`; the fixed-box part reuses its individual DCT. Thus there is
no hidden switch of event radius. Coefficient positivity is imported from
`N2ProfileClassTwoTermPositivity20260927.lean` and applied by the new
`profileClassSingleRootRareRate_pos` theorem. The result remains
specific to explicit physical boxes in the periodic profile class, with no
canonical selected-cell equivalence claim.
