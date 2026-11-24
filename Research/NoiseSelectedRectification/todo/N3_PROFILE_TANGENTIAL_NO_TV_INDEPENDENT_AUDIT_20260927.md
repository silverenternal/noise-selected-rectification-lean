# Independent audit: no scaled total-variation limit for the tangential correction

Date: 2026-09-27. Scope: the `PeriodicSimpleRootProfile` physical Gaussian posterior and the proposition `prop:profile-tangential-no-tv` in `manuscript/second_stage_periodic/profile_class_core.tex` as inspected on this date. Verdict: **mathematically correct**, subject to the explicit formal boundary below.

## Exact measure and coefficient checks

The positive-noise posterior is the normalized density `profileClassDensity profile ε` on `ℝ×ℝ`. In new `N3ProfileTangentialPhysicalAtomlessness20260927.lean`, `profilePhysicalPosteriorMeasure` uses that exact density divided by its true full-plane integral. `profileClassDensity_integral_pos` proves the denominator is strictly positive for every real `ε` as Lean's totalized expression; its physical interpretation here is for `ε>0`. `profilePhysicalPosteriorMeasure_isProbability` proves it has mass one, and `profilePhysicalPosteriorMeasure_integral_eq_expectation` proves equality of its integrals with the existing `profileClassPhysicalPosteriorExpectation` Bayes quotient for every real-valued test. Thus the new singleton theorem is an instance of the **same true physical posterior** at positive noise, not merely an unspecified planar `withDensity` measure.

`profilePhysicalPosterior_tangential_singleton_zero` proves its first-coordinate marginal assigns zero mass to every singleton. The source proof reduces the preimage of `{a}` to `{a}×ℝ`, a planar null vertical line. Moreover `profilePhysicalPosterior_tangential_rootSet_zero` proves zero mass on the **entire** countable repeated-root set, using `N3ProfileTangentialCountableRootNull20260927.lean`. The sheet limit is `profileSheetProbabilityDensity profile s · ds`, so it is atomless as well.

The weighted first-variation theorem identifies the bounded-continuous tangential correction as the finite signed measure

`ν_g = L_g⁻¹ [Σ_i a_i δ_{a(i)} − A_g ρ_g(s) ds]`.

`isolatedCellCoefficient_pos` gives `a_i>0`, `profileSheetFirstCoefficient_pos` gives `L_g>0`, and `P1PeriodicProfileGeometry.periodicRootPoint_label_injective` ensures no other root label contributes to `{a(i)}`. Therefore `ν_g({a(i)})=a_i/L_g>0`. The two atomless marginals vanish on that singleton for **every** `ε>0`, so evaluating `ε⁻¹(Π^s_{g,ε}−Π^s_{g,0})−ν_g` on it gives exactly `−a_i/L_g`. Any total-variation seminorm or absolute-set-supremum dominates `a_i/L_g`; no scaled TV convergence follows. This is compatible with the proved bounded-continuous first variation because test convergence is weaker than TV convergence.

For the stronger all-root-set statement, the root set is countable and its full positive atomic mass is `A_g/L_g`, while both finite-noise and sheet marginals give it zero mass. `N3ProfileTangentialSignedTVObstruction20260927.lean`, added after this initial audit, now proves the actual signed-measure evaluation `ν_g(roots)=A_g/L_g`, the scaled error's exact root-set value `−A_g/L_g`, and the corresponding positive lower bound on Lean's vector-measure uniform set-evaluation bound; see `N3_PROFILE_TANGENTIAL_SIGNED_TV_OBSTRUCTION_LEAN_AUDIT_20260927.md`.

## Formal boundary and reproduction

The newer signed-measure module now packages the true posterior, Dirac root sum, sheet law, exact whole-root-set scaled-error evaluation, and a semivariation-bound lower inequality. It identifies the signed integral with the first-variation coefficient for unit-bounded continuous tests and directly proves the true-measure limit for any continuous tangential test with a supplied positive finite bound. The module does **not** identify a particular paper TV norm with Lean's `variation`. Nor does this result say that the *unscaled* posterior fails BL convergence; its BL distance tends to zero at exact linear order.

Reproduced from repository root:

```text
lake build Research.NoiseSelectedRectification.N3ProfileTangentialCountableRootNull20260927
Build completed successfully (8770 jobs).
lake env lean Research/NoiseSelectedRectification/N3ProfileTangentialPhysicalAtomlessness20260927.lean
exit 0; the four printed axiom lists contain only propext, Classical.choice, Quot.sound.
```

The standalone command is the focused Lean check because the new module has not been registered as a Lake target in the shared `lakefile.lean`. A full project build and shared ledger registration remain separate integration steps. No shared manuscript, `todo.json`, ledger, or `lakefile.lean` was modified by this audit.
