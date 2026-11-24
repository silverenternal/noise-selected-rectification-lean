# Actual signed-measure root-set obstruction: Lean audit

Date: 2026-09-27. Status: **focused Lake target passed**; a fresh full-repository integration check is separate. This note supersedes the narrower formal-boundary sentence in `N3_PROFILE_TANGENTIAL_NO_TV_INDEPENDENT_AUDIT_20260927.md` for the entire-root-set evaluation.

`N3ProfileTangentialSignedTVObstruction20260927.lean` constructs three actual measure objects:

1. `rootAtomicTangentialMeasure profile` is the countable `Measure.sum` of Dirac masses at each physical `r+nP`, with the **proved** coefficient `isolatedCellCoefficient profile i`. `rootAtomicTangentialMeasure_rootSet` and `_univ` use `summable_isolatedCellCoefficient` and `ENNReal.ofReal_tsum_of_nonneg` to show its mass on the whole physical root set and whole line equals `ENNReal.ofReal A_g`. No coefficient-sum equality is assumed as a new hypothesis. The measure is proved finite.
2. `sheetTangentialMeasure profile` is `volume.withDensity` of the already identified normalized sheet density `profileSheetProbabilityDensity`. Its density is proved nonnegative and integrable by a Gaussian dominator, so it is a finite measure. Absolute continuity makes the countable root set null.
3. `profilePhysicalPosteriorMeasure profile ε` is imported from `N3ProfileTangentialPhysicalAtomlessness20260927.lean`. That module proves it is a probability measure, its integrals equal the existing actual Bayes expectation, and its tangential marginal gives zero mass to the entire repeated-root set.

`signedFirstTangentialCorrection` is a genuine `SignedMeasure ℝ`: `L_g⁻¹` times the atomic signed measure minus `(A_g/L_g)` times the sheet signed measure. `scaledTangentialFirstVariationError` is the genuine signed-measure difference

`ε⁻¹[(Π^s_{g,ε}) − Π^s_{g,0}] − signedFirstTangentialCorrection`.

The theorem `scaledTangentialFirstVariationError_rootSet` proves, for **every real `ε` as a totalized Lean expression** (hence every physical `ε>0`),

`scaledTangentialFirstVariationError profile ε profile.repeatedRoots = −A_g/L_g`.

`scaledTangentialFirstVariationError_rootSet_abs_pos` proves the absolute value is strictly positive from `isolatedTotalCoefficient_pos` and `profileSheetFirstCoefficient_pos`. `scaledTangentialFirstVariationError_bound_lower` further proves the **Lean vector-measure uniform set-evaluation bound** (semivariation bound) is at least `A_g/L_g` at every noise level. `N3ProfileTangentialVariationLower20260927.lean` now proves the stronger named Mathlib full-variation lower bound, including finiteness and its real-valued `variation.real univ` form. The common probability-distance convention with a factor of `1/2` is distinct from this full-variation mass.

Reproduction from repository root:

```text
lake build Research.NoiseSelectedRectification.N3ProfileTangentialSignedTVObstruction20260927
Build completed successfully (8830 jobs); all seven #print axioms outputs:
[propext, Classical.choice, Quot.sound].
```

The same new module also proves `rootAtomicTangentialMeasure_integral` by the countable Dirac-integral theorem and `sheetTangentialMeasure_integral` by the explicit density change of measure. Their `SignedMeasure` combination is `signedFirstTangentialCorrection_integral_eq_firstVariationCoefficient`: for every **unit-bounded continuous** tangential test, its signed integral equals exactly the coefficient of the existing `profileClassPhysicalPosterior_tangential_firstVariation` theorem. `actualTangentialMeasure_firstVariation_limit_unit` goes further: the scaled difference of integrals against the **true physical posterior's first-coordinate pushforward** and the sheet probability measure tends to this signed-measure integral. `actualTangentialMeasure_firstVariation_limit_bounded` proves the same for any continuous test with an explicitly supplied positive finite bound `M`, using certified scaling; every bounded continuous real test admits such an `M`. Thus the paper's “same signed correction” is now connected to the actual measure objects in Lean across its stated test class. No `W₁` statement is implied, and the unscaled BL convergence remains intact.
