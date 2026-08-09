# Phase-II independent claim charter: NSR-S

## Status

This document fixes the **only** Phase-II paper-level claim presently allowed
to receive proof effort.  It is a target theorem, not an already proved
result and not a historical-priority assertion.  Its novelty is provisional:
the statement has survived the listed theorem-level comparators, but it may
be promoted only after the completed theorem is checked again line by line.

## The claim to prove

Call a residual `F : R^d -> R^m` **NSR-S admissible** when its literal fibre

~~~
Sigma = {x : F(x) = y} = disjointUnion_{alpha in A} S_alpha
~~~

is a countable locally finite union of closed embedded `C^2` strata, possibly
with different normal codimensions `r_alpha`, and the following quantities
are obtained from `F` and these literal strata:

1. the injective normal derivative
   `A_alpha(s) = DF(s)|N_s S_alpha` and its Gram factor
   `J_alpha(s) = sqrt(det(A_alpha(s)^* A_alpha(s)))`;
2. a usable radius formed from an actual normal reach and the actual Taylor
   remainder of `F`, whose strict tube images are physically disjoint;
3. near-level nonescape: one residual sublevel is contained in those literal
   tubes; and
4. one explicit Gaussian-weighted intrinsic complexity integral `G_q(F)`
   built from the preceding derivative, radius, and remainder fields.

No chart enumeration, summable majorant, allocation trace, posterior tail, or
limiting measure may be an assumption hidden inside this definition.

> **NSR-S theorem target.** If `F` is NSR-S admissible and `G_q(F)<∞`, then
> the genuine finite-noise posterior
>
> ~~~
> mu_epsilon(dx) = Z_epsilon^(-1)
>   exp(-|x|^2/2 - |F(x)-y|^2/(2 epsilon^2)) dx
> ~~~
>
> has evidence of order `epsilon^r_*`, where
> `r_* = min_alpha r_alpha`, and converges in bounded-Lipschitz topology to
> the normalized mixture on the minimum-codimension strata with density
> `exp(-|s|^2/2)/J_alpha(s)` against their intrinsic Hausdorff measures.
> If the global complexity/nonescape mechanism is removed, there is a smooth
> residual with regular separated local branches for which the actual
> normalized posterior is not tight along a noise sequence.

This is the entire independent claim: a geometry-derived, nonproper,
countable, variable-codimension posterior-selection theorem plus a realised
sharpness obstruction.  It does **not** claim a new local coarea formula,
general singular-learning asymptotics, a graph-lift posterior result, or any
flow/RLF/Brenier theorem.

## Why this is the right novelty boundary

The novelty test is about the complete implication, not isolated ingredients.

| Comparator | What it already supplies | NSR-S must still add |
| --- | --- | --- |
| Léger--Vialard geometric Laplace | One regular graph with uniform local/exterior hypotheses | Countable nonproper physical allocation and a tail derived from one `F`-side budget |
| Cottom--Olsson residual/graph posteriors | A unique regular graph and supplied outside-tube domination | Variable-codimension competition and geometry-derived, not supplied, global control |
| Ievlev stratified Laplace | Compact finite stratification with an adapted normal-cell disintegration supplied as input | Nonproper countable fibre and derivation of physical allocation/tail from the residual geometry |
| Minea--Păltănea countable maxima | Compact, isolated, ordered maxima and a possible residual endpoint mass | Hausdorff/Fixman mixture of positive-dimensional strata and a genuine posterior BL law |
| Barbe asymptotic sets / Watanabe singular learning | Respectively moving-tail asymptotics and large-sample singular learning | Fixed-observation, small residual-noise posterior law with the stated geometric selection mechanism |

The source search currently found no source with the exact NSR-S conclusion.
That is a **non-subsumption finding**, not proof of historical firstness.  The
claim is automatically retired or narrowed if a primary source covers the
finished hypotheses and conclusion, or if `G_q(F)` turns out to be only a
renamed summable chart envelope.

The current theorem-level four-way implication tests are recorded in
[P2_N0_COMPARATOR_MATRIX.md](P2_N0_COMPARATOR_MATRIX.md).  They are a
negative screen only: each “No” identifies a mismatch of stated hypotheses or
conclusions, not a claim of historical priority.

### Checked source anchors

- F. Léger and F.-X. Vialard, [*A Geometric Laplace Method*](https://doi.org/10.2140/paa.2023.5.1041): the required one-regular-graph local benchmark.
- J. Cottom and E. Olsson, [*Constraint residuals, graph posteriors, and determinant-corrected full-space targets*](https://arxiv.org/abs/2606.09594): the residual-versus-graph target comparator.
- P. Ievlev, [*Laplace Asymptotics near Stratified Minimum Sets*](https://arxiv.org/abs/2608.02626): the closest current stratified-Laplace framework; it assumes a compact finite stratification and supplied adapted disintegration.
- B. Minea and E. Păltănea, [*Laplace’s method for the case of a countably infinite set of global maximum points*](https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf): the countable-tail sharpness comparator.
- A. Barbe, [*Approximation of Integrals over Asymptotic Sets*](https://arxiv.org/abs/math/0312132): the moving-asymptotic-set comparator.
- T. Tao, [*A slightly longer Lean 4 proof tour*](https://terrytao.wordpress.com/2023/12/05/a-slightly-longer-lean-4-proof-tour/): the explicit lower-case-blueprint workflow used here.

## Reused, already closed material

- `P2ProfilePosteriorMeasure.lean`: actual probability posterior and BL limit
  for the nonperiodic profile calibration.
- `P1EscapingPosteriorMeasureTightness.lean`: an actual escaping posterior,
  not merely a failed local integral argument.
- `P1CertifiedPhysicalAtlasTheorem.lean` and
  `P1ActualPosteriorAssembly.lean`: the conditional countable quotient and
  observable assembly that NSR-S must feed without weakening it.
- `P2PositiveProductNormalChart.lean` and
  `P2NonperiodicSheetGeometry.lean`: the direct/inverse normal-Jacobian
  orientation and a variable-scale concrete calibration.
- `P2_R0_R1_PROOF_MAP.md`: a separate radial OU stress test; it cannot be
  used as a shortcut to NSR-S.

## Blueprint-first implementation contract

Every NSR-S theorem node has two inseparable artifacts:

1. a human-readable proof blueprint stating its exact hypotheses, the source
   of every constant, and its use in the next node; and
2. a Lean declaration whose dependencies match that blueprint.

This mirrors the workflow described by Terence Tao for the PFR/Lean project:
write the lower-case proof blueprint before formalisation, keep a visible
dependency graph, and do not treat a locally compiling lemma as a closed
global argument.  Every node must also carry a counterexample or a reason why
its failure cannot be removed.

## Promotion rules

The claim is eligible for manuscript drafting only if all of the following
are true:

1. no NSR-S assumption is a disguised atlas, summability, tail, or posterior
   conclusion;
2. the physical allocation, local inverse coordinates, uniform envelope, and
   positive evidence are actually derived from the declared `F`-side class;
3. the final theorem uses the true finite posterior and proves BL convergence;
4. the periodic mixed-codimension witness instantiates every class hypothesis
   without imported coefficient series; and
5. the final theorem-level source gate passes against the complete statement.

Until then, use the phrase “NSR-S theorem target”, never “new theorem” or
“first theorem”.
