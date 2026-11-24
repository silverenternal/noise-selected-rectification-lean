# Profile-class rare isolated posterior rate

Fix `profile : PeriodicSimpleRootProfile`. Let `ρ` be the **same** physical
root-box radius produced by
`exists_profileClassPhysicalRootUnionMass_secondOrder_limit`; its measurable
event is the literal union `⋃ r ∈ roots, ⋃ n : ℤ, profileClassRootBox profile ρ r n`.
For positive noise define the actual Gaussian-prior posterior probability of
this event by its Bayes integral

\[
 \Pi_{g,\varepsilon}(I_\rho)=
 \frac{\int_{I_\rho}e^{-(s^2+y^2)/2}
                  e^{-\|F_g(s,y)\|^2/(2\varepsilon^2)}\,ds\,dy}
      {\int_{\mathbb R^2}e^{-(s^2+y^2)/2}
                  e^{-\|F_g(s,y)\|^2/(2\varepsilon^2)}\,ds\,dy}.
\]

The standard Gaussian normalizing factor cancels, but the denominator is
still the **complete physical evidence** `profileClassFullEvidence`, not a
sheet-only surrogate. The coefficient (A_g) is the proved countable sum of
`isolatedCellCoefficient`; (L_g) is `profileSheetFirstCoefficient`.

Use `profileClassFullEvidence_unconditional_twoTerm` to derive
`E_g(ε)/ε → L_g>0`, hence eventual positivity of the actual Bayes
denominator. The already proved same-ρ isolated-union theorem gives
`I_g(ε)/ε² → A_g`. The generic theorem
`rarePosteriorRate_of_physical_partition` can then combine the exact
sheet/root/cemetery partition, sheet remainder, cemetery decay, and the
literal Bayes identity to prove
`Π_{g,ε}(I_ρ)/ε → A_g/L_g > 0`.

This is a posterior statement only after the event and denominator are
identified with the physical integrals above and denominator positivity is
proved. It is not a formal ratio of two arbitrary functions.

**Lean status:** `N2ProfileClassRarePosteriorRate20260927.lean` now proves
`exists_profileClassPosteriorRootUnion_rareRate`. Its posterior probability
is defined by the literal numerator and full-plane likelihood integrals;
the proof establishes eventual positivity of the complete evidence, the
Bayes identity with the normalized physical masses, the limit (A_g/L_g),
and strict positivity of that limit. No extra posterior-law assumption is
passed to the generic rate theorem.
