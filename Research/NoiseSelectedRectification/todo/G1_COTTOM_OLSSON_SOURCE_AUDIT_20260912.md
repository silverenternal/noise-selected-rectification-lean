# G1 Cottom--Olsson source audit (2026-09-12)

This is a theorem-scope audit, not a priority or novelty claim.

## Source identity

- Cottom & Olsson, *Constraint residuals, graph posteriors, and determinant-corrected full-space targets in Bayesian inverse problems*, arXiv:2606.09594.
- Source archive: `https://export.arxiv.org/src/2606.09594`.
- Downloaded archive SHA-256: `ccb231e9f9f1c7db7c1ebe7118378bfba9388ab8463c277f3cf840878cfe25fa`.
- Extracted source: `main.tex`; line locations below refer to the extracted source inspection.

## Theorem-level scope checked

The well-posed state-equation assumption (source lines 141--145) requires a
unique solution `u = G(theta)` for every parameter, a `C^1` residual, a
nonsingular state Jacobian on the graph, and a `C^1` graph map.  The separate
uniform residual-coordinate assumption (lines 234--335) supplies one uniform
residual-coordinate ball/diffeomorphism per parameter, measurable inverse
coordinates, two outside-tube negligibility limits, two integrable dominated
bounds after residual scaling, and finite positive limiting normalizers.  The
Penalty Limit theorem (around line 364 and following) concludes a weak limit
for the parameter marginal, with density weighted by
`abs(det D_u c(theta,G(theta)))^(-1)`; its determinant-corrected variant gives
the graph-lifted reduced target.

The paper explicitly distinguishes the reduced posterior, its graph lift, and
the residual-noise posterior.  The source therefore gives a regular
single-branch graph/residual comparator with supplied uniform tail and
 domination hypotheses.

## Four implication checks against NSR-S

1. **NSR-S implies Cottom--Olsson hypotheses: no in general.** NSR-S permits
   countably many strata, noncompact fibres, variable codimension, and no
   globally unique single graph branch.
2. **Cottom--Olsson hypotheses imply NSR-S hypotheses: no.** The supplied
   graph, residual-coordinate family, tail limits, and dominated bounds do not
   derive an F-side physical allocation, a countable stratum budget, or the
   intrinsic `G_q` bridge required by NSR-S.
3. **Cottom--Olsson conclusion implies the NSR-S posterior law: no.** Their
   conclusion is a parameter-marginal weak limit / graph-target correction in
   a single regular graph setting, not an ambient bounded-Lipschitz mixture
   over variable-codimension literal strata.
4. **NSR-S conclusion implies Cottom--Olsson conclusion: no in general.** A
   general NSR-S object need not have the unique graph, state-Jacobian, or
   uniform residual-coordinate hypotheses needed by their theorem.

## G1 consequence

This source audit confirms Cottom--Olsson as a target-measure comparator and
also confirms the graph/residual distinction already recorded in the matrix.
It does not close the intrinsic-`G_q` versus summable-atlas non-equivalence
proof.  G1-1 and G1-2 therefore remain `in_progress`.
