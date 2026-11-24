# Referee audit of second-stage periodic core formulas

Date: 2026-09-27. Scope: `manuscript/second_stage_periodic/profile_class_core.tex` and `periodic_core.tex` against the current Lean declarations. This independent note records required corrections; it does not edit the manuscripts or shared ledgers.

## Findings requiring revision

1. **Stale formal-status claim in the class manuscript.** `profile_class_core.tex:1–4`, `:229–230`, and `:303–306` say that the class-level rare posterior event theorem has not been checked in Lean and call the corollary only paper-level. `N2ProfileClassRarePosteriorRate20260927.lean` now defines the actual root-union Bayes ratio and proves `exists_profileClassPosteriorRootUnion_rareRate`, including eventual positive full evidence and the positive limit \(A_g/L_g\), for the same physical union radius furnished by the root-union producer. Update these three status passages and the crosswalk. The mathematical Bayes-ratio proof in the manuscript is correct.

2. **Clarify the location of the Gaussian normalizer in the class crosswalk.** `profile_class_core.tex:73–84` describes producer `profilePhysicalDensity` and consumer `profileClassDensity` using an unqualified duplicated name. The precise identity in `N2ProfileClassFullEvidenceFromGeometry20260927.normalized_density_eq_classDensity` is
   `N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity = standardGaussianNormalizingConstant 2 * N2ProfileClassPhysicalCemetery20260927.profileClassDensity`.
   State this explicitly, or give both modules in the crosswalk. This is an auditability correction rather than a wrong \(L_g\) or \(A_g\).

3. **Remove an out-of-date scope sentence from the sine/perturbation manuscript.** `periodic_core.tex:384–386` says “the theorem does not establish a class-level result for arbitrary periodic or noncompact maps.” It is true of the particular comparison proof, but now reads as a denial of the adjacent proved `PeriodicSimpleRootProfile` class theorem. Say that the pointwise comparison \(g^2\ge h^2\) is special to the perturbation, while the separate class theorem uses periodic simple-root geometry and a Gaussian majorant. Do not imply an unrestricted arbitrary-periodic theorem.

## Checks passed at theorem/formula level

| Item | Manuscript claim | Lean / calculation check |
| --- | --- | --- |
| Gaussian normalization | `profile_class_core.tex:23–27,49–61`; `periodic_core.tex:10–18,41–50` | Full evidence is `standardGaussianNormalizingConstant 2 * ∫ unnormalized density`; the prior is \((2\pi)^{-1}e^{-(s^2+y^2)/2}\). Normal integration gives \(L_g=(2\pi)^{-1/2}\int e^{-s^2/2}/\sqrt{1+g(s)^2}\,ds\). No missing \(2\pi\) factor found. |
| Isolated coefficient | Class `:54–56,237–273`; sine `periodic_core.tex:48–50,170–190` | `N2ProfileClassIsolatedSeries.isolatedCellCoefficient` is \(e^{-(a^2+1)/2}/|g'(a)|\). At sine roots \(|g'(n)|=\pi\), matching \(a_n=e^{-(n^2+1)/2}/\pi\). The two-dimensional Gaussian integral cancels the prior's \(2\pi\) factor. |
| Root labels and physical boxes | Class `:9–17,33–44,116–125` | \(r\in[0,P)\) makes \((r,n)\mapsto r+nP\) injective; `periodicRootPoint_label_injective` is used by `rootBoxFamily_pairwise_disjoint`. A common radius satisfies \(2\rho\le\sigma\). No double counting or box overlap found. |
| Sheet boundary | Class `:35–47`; sine `periodic_core.tex:25–34` | Class uses \(|y|<1/2\), sine uses \(|y|\le1/2\); the difference is two Gaussian-null horizontal lines. The cemetery is the literal complement in each proof, so the exact partition and integrals agree. No boundary mass is lost. |
| Genuine posterior | Class `:200–230`; sine `periodic_core.tex:15–23,60–73,212–244` | Numerator is the actual likelihood integral over a physical event; denominator is full-plane evidence. `N2ProfileClassRarePosteriorRate.profileClassPosteriorRootUnionProbability_bayes` and `N2PeriodicExplicitRarePosteriorRate.explicitGaussianPosterior_eventMass_eq_ratio` verify the corresponding ratios. No within-cell renormalization was found. |
| Cubic degeneracy | `periodic_core.tex:388–434` | `N3CubicPeriodicDegeneracy20260927` proves the unnormalized \(4e^{-8503}t^4\) lower bound and divergence after \(\varepsilon=t^3\); multiplying by \((2\pi)^{-1}\) gives the manuscript's \(M_t\) bound. For \(t<1/4\), \(B_t\subset C_0\). The text correctly limits the conclusion to failure of a uniform \(O(\varepsilon^2)\) isolated-box bound, without claiming a full evidence asymptotic. |

No substantive coefficient, allocation, or posterior-definition error was found in the reviewed passages. The class proof's exact root-union/consumer bridge is in `N2ProfileClassFullEvidenceFromGeometry20260927.lean`; the unconditional full-evidence theorem and coefficient positivity are in `N2ProfileClassTwoTermPositivity20260927.lean`. This audit is a source comparison, not a new Lean compilation.
