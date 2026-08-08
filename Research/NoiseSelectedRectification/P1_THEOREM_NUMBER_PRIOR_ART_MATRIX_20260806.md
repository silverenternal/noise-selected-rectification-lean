# P1 theorem-level prior-art matrix (theorem/assumption/conclusion)

Status: active hostile audit for O2→O4 submission boundary, 2026-08-06.

This is the required theorem-number expansion of the statement-level matrix.
Each row is checked against the final P1 target in
`P1_EXACT_THEOREM_TARGET.md` and `P1_STATEMENT_LEVEL_PRIOR_ART_MATRIX_20260806.md`.

## Matrix (targeted comparison)

| Source / theorem | Assumptions at theorem level | P1 target conclusion | Mismatch vs P1 and status |
|---|---|---|---|
| Xu et al. (2026), CoCoS, *Co-Area Correction* — Theorem 1 (arXiv:2606.04804) | Finite-dimensional `C^2` map `F`, full row rank `DF` on the zero fibre, full-row-rank tubular correction setting, explicit residual scaling/approximate-identity regime; posterior target is Hausdorff coarea with regular Jacobian weight. | Regular full-row-rank residual posterior limit with coarea/Fixman-like `\pi/J` factor. | P1 is not a full-row-rank-only theorem; it requires *countable nonproper clean strata* and *variable codimensions* plus a derived `G_q`/allocation/tail framework. Verdict: **non-subsuming; strict extension needed**. |
| Cottom & Olsson (2026), *Constraint residuals, graph posteriors, and determinant-corrected full-space targets* — Assumption 2 / Theorem 1 (arXiv:2606.09594) | Finite-dimensional parameter–state model with unique smooth graph solution, nonsingular graph derivative, explicit tube-outside decay and dominated-convergence postulates, finite nonzero limits for normalized constants. | One regular graph residual limit and graph-lifted target under determinant correction. | P1 may match only the graph-specialized codimension-constant branch; does not cover countable nonproper strata, codimension competition, allocation consistency, or derived complexity-driven tightness. Verdict: **non-subsuming comparator**. |
| Au, Graham, Thiery (2023), *Manifold lifting: scaling MCMC to vanishing noise* — §3 formulas (3.3)–(3.4) + regularity lemmas | Regular lifted representation with noise-augmented full-rank constraints and lifted coarea formula assumptions; dynamic equivalence theorems for constrained flows. | Explicit regular lifted coarea correction under full-rank and positive-noise regularization. | P1 is not about a lifted positive-noise regularization proof architecture; it is a fixed-fibre, zero-noise posterior-law theorem. Verdict: **standard regular baseline only**. |
| Léger–Vialard (2023), *A Geometric Laplace Method* — main Laplace theorem (Assumption 2.1, theorem body) | One global `C^3` graph manifold structure with uniform nondegenerate tube, fixed quadratic remainder and gap controls, and compact `C^k`/regularity envelope on the active chart family. | Quantified expansion to a local graph-supported normal form. | P1 can be a genuine extension only if it derives countable/variable-rank allocation and tightness from intrinsic clean-fibre data; local graph case is covered and cannot be claimed as novelty. Verdict: **non-subsuming local expansion comparator**. |
| Ievlev (2026), *Laplace Asymptotics near Stratified Minimum Sets* — arXiv:2608.02626, Assumptions 2.1/2.3 and Theorem 3.23 | `M={f=f_0}` is compact and has a **finite** `C^2` stratification. Assumption 2.1 supplies an exterior separation gap. Assumption 2.3 supplies a finite almost-everywhere disjoint adapted normal-cell COV/disintegration. Theorem 3.23 then sums finitely many supplied piecewise expansions. The paper explicitly says it does not derive the normal-cell disintegration from arbitrary stratification. | General scalar real-Laplace leading asymptotic for finite compact stratifications with cellwise variable dimensions/weights. | **Theorem text checked.** It does not subsume the completed periodic route: that route has a noncompact sheet plus a countably infinite isolated family, derives its literal allocation and exterior energy gap from its map, and proves normalized posterior-law—not merely scalar-integral—asymptotics. It is, however, a direct warning that any future broad P1 theorem which merely assumes finite adapted cells/tightness is covered in method and must establish a genuinely noncompact/countable posterior-law extension. Verdict: **no broad P1 novelty or submission route is claimed from the current package.** |
| Minea–Paltanea (2015), *Laplace’s method for the case of a countably infinite set of global maximum points* — Theorem 1 | Countable ordered isolated maxima on 1D compact interval with nondegenerate second derivatives, possible endpoint residual term `B f(b)`, compactness/summability hypotheses, and scalar integral framework. | Coefficient summability plus residual `B` term; no posterior law statement on noncompact manifolds. | P1 uses this as sharpness template (escaped mass obstruction), but P1 requires geometric derivation of an *ambient posterior* and bounded-Lipschitz law. Verdict: **important sharpness pressure, not a substitute theorem**. |
| Barbe (2003), *Approximation of Integrals over Asymptotic Sets...* — Theorem 5.1 / Corollary 5.3 | Asymptotic moving-set regime `A_t` with `I(A_t)→∞`, fixed-dimension dominating manifold, detailed curvature/normal-flow/tail assumptions, weak rescaling conditions on dominating measure. | Limiting rescaled conditional law on shifted/squeezed geometric sets in an asymptotic-set framework. | Different limit object and asymptotic regime than P1’s fixed-observation small-noise posterior law on a countable clean fibre. Verdict: **distinct statement, cannot subsume**; still must keep explicit `q`-field/tail derivation route separate. |
| Helin & Kretschmann (2022), Non-asymptotic error estimates for Laplace approx — Theorem 3.4 | Finite-dimensional square inverse problem `G: R^d→R^d`, unique nondegenerate MAP, global bounded third-derivative and quadratic control. | Gaussian local TV approximation around one minimizer. | P1 is multi-branch/noncompact and countable-stratum; uniqueness/hessian assumptions do not hold in P1 class. Verdict: **strictly weaker comparator**. |
| Watanabe (2009/2022), singular learning limit / asymptotic theory — Theorem-level claims | Bayesian large-sample singular learning setup with empirical Hamiltonian/resolved singularities, compact priors, renormalized posterior normalization. | General singular posterior asymptotics and learning/generalization rates. | Not in fixed-noise Gaussian residual-measurement setting and not a direct ambient posterior-law statement for noncompact clean fibres. Verdict: **background warning only**. |
| Spokoiny (2022 preprint), non-asymptotic Laplace bounds — Theorem-level claims | Finite-dimensional statistical model with effective dimension and high-confidence local approximation assumptions. | TV bounds for Gaussian Laplace approximation under localization. | Does not cover countable competing clean strata, global allocation, or exact posterior limit law requested by P1. Verdict: **must compare and reject any generic-laplace shortcut**. |
| Xu et al. 2026, same source, Appendix-level assumptions | Appendix-level localization/regularity used to justify approximation steps; details require explicit line-by-line reuse. | If Appendix includes hidden global localization, theorem boundary may tighten. | Any inferred hidden assumptions must be checked before final O4 claim; if hidden assumptions already match P1 class, subtraction of novelty risk must be handled. Status: **unresolved until full line-by-line Appendix pass completes**. |

## Audit outcome against the P1 target

Current hostile outcome is still the same: P1 is only defensible as a new theorem if it proves

1. a **variable-codimension**, countable clean-strata ambient posterior law from intrinsic geometry;
2. a **derived** geometric complexity/tightness condition (`G_q`) that is not postulated;
3. **physical allocation + trace partition** that preserves the `pi/J` leading coefficient across overlapping charts; and
4. an **escaping-mass sharpness counterexample** in an explicit posterior setting.

At present these are O2 geometry obligations, so hostile novelty review is **complete at statement level** but final O4 manuscript-clearness remains conditional.

## References used for this matrix

- Xu et al. (2026), arXiv:2606.04804.
- Cottom & Olsson (2026), arXiv:2606.09594.
- Au, Graham, Thiery (2023), JRSS B.
- Léger & Vialard (2023), PAA.
- Minea–Paltanea (2015), `J. Math. Anal. Appl.`.
- Barbe (2003), arXiv:math/0312132.
- Helin & Kretschmann (2022), *Numerische Mathematik*.
- Watanabe (2009/2022), singular learning literature.
- Spokoiny (2022), preprint.
