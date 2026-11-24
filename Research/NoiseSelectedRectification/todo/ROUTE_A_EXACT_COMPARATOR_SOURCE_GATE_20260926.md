# Route-A exact comparator and source-priority gate (2026-09-26)

## Status

**`open_source_gate` / `candidate_not_yet_promoted`.**  This is a theorem-level
scope audit for the certificate-relative Route-A candidate.  It is not a
historical-priority or novelty claim. A named conditional Lean declaration
and aligned blueprint now exist, but that declaration is a conjunction of an
independent physical triple-tail estimate and BL convergence from the
caller-supplied whole-law `htail`. The actual-posterior bridge described
below has no matching Lean declaration, so this gate cannot be marked passed.

The active second-stage scope excludes QTDS, the rejected original JMAA
submission, R4, and R7.  Their records are archival and are not comparator
evidence for this gate.

## Candidate statement under review

The **future target**, not the current named declaration, is the following
certificate-relative implication.
For a countable measurable allocation `(s_i)`, measurable embeddings `f_i`,
source measure `μ`, declared physical cell measures `ν_i`, and a common finite
`C`, assume

```
ν_i ≤ C • Measure.map f_i μ
```

for every allocated cell.  Assume also literal countable numerator/denominator
reassembly, a summable nonnegative chart-observable majorant, fixed-cell
convergence, vanishing complement, and a positive denominator limit.  Then,
for every bounded-Lipschitz observable, the normalized actual posterior tends
to the quotient of the summed cell limits by the denominator limit.

This would be a conditional theorem about the **actual** posterior. It does not
claim that general F-side NSR geometry constructs `f_i`, `ν_i`, the domination
certificate, the common majorant, fixed-cell limits, or reassembly.

## Theorem-level comparator matrix

| Source | What the checked source proves | Exact relation to Route-A candidate | Gate decision |
|---|---|---|---|
| Léger--Vialard, *A Geometric Laplace Method*, Assumption 2.1/main theorem; `todo/G1_LEGER_VIALARD_SOURCE_AUDIT_20260912.md` | One smooth graph/diffeomorphism, uniform tube, regularity and exterior gap; a local geometric Laplace expansion. | It can cover a one-cell local specialization after the Route-A certificates are supplied. It does not provide a countable allocation, declared physical measures, literal posterior reassembly, or the common certificate-relative majorant. Route-A does not imply their one-graph hypotheses in general. | `scope_mismatch`; recheck against exact declaration.
| Cottom--Olsson, Assumption 2/Theorem 1; `todo/G1_COTTOM_OLSSON_SOURCE_AUDIT_20260912.md` | Unique smooth state graph, nonsingular state Jacobian, supplied outside-tube decay, and residual/coarea versus graph-lift posterior distinction. | A one-graph Route-A instance may reduce to this comparator. The candidate's countable allocation and explicit physical-measure certificate are not supplied by the source; its conclusion does not identify the Route-A actual posterior in general. | `scope_mismatch`; target-measure distinction mandatory.
| Ievlev, Assumptions 2.1/2.3/Theorem 3.23; `todo/G1_IEVLEV_PRIMARY_RECOVERY_20260914.md` | Compact finite stratification with supplied adapted normal-cell disintegration and conditional scalar assembly. | The source is the closest finite-stratified comparator. It does not derive Route-A's physical certificate, countable ownership, or actual-posterior reassembly. Route-A's certificate-relative theorem is strictly conditional at this boundary. | `scope_mismatch`; source-level replay pending exact declaration.
| Minea--Păltănea, Theorems 1--3; `todo/G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md` | Countably many isolated scalar maxima on a compact interval, with an endpoint residual-mass term and explicit tail assumptions. | It supplies a sharp scalar head/tail warning, but not a physical image measure, bounded-Lipschitz posterior, or positive-dimensional cell allocation. The Route-A complement hypothesis plays an analogous role only after proof, not by citation. | `analytic_comparator`; no subsumption.
| Barbe, Theorem 5.1/Corollary 5.3; `todo/G1_BARBE_SOURCE_AUDIT_20260912.md` | Moving asymptotic sets, fixed-dimensional dominating manifold, normal-flow hypotheses, and a rescaled conditional law. | Route-A fixes an observation and assembles small-noise mass over allocated cells; it is not Barbe's moving-set regime. Neither theorem supplies the other's hypotheses or conclusion without a new reduction. | `regime_mismatch`; no subsumption.
| Watanabe 2022 singular-learning review, named resolution theorem and equations audited in `todo/G1_WATANABE_2022_SINGULAR_LEARNING_PRIMARY_AUDIT_20260924.md` | Compact analytic/proper resolution, empirical singular-learning normalization, and RLCT/free-energy conclusions. | It does not state the fixed-observation actual posterior BL limit with explicit countable physical cells and certificate domination. Route-A does not imply compact analytic resolution or the empirical hypotheses. | `scope_mismatch`; not a priority result.

## Four implication directions

For each row the required future replay is: (i) candidate hypotheses imply source
hypotheses, (ii) source hypotheses imply candidate hypotheses, (iii) source
conclusion implies the candidate BL conclusion, and (iv) candidate conclusion
implies the source conclusion.  The current source records justify only the
scoped negative decisions above.  No direction is promoted to a universal
formal implication, because the current registered declaration does not prove
the candidate actual-posterior bridge and the source assumptions use different
objects in several rows.

The strongest currently justified sentence is therefore:

> The checked comparators cover local graph, finite-stratified, scalar
> countable-maxima, moving-set, and compact singular-learning regimes, but no
> checked source has been shown to subsume the proposed certificate-relative
> actual-posterior target. The current named Lean result is weaker and has
> not been given a theorem-level priority determination.

This is a **non-subsumption screen**, not evidence of firstness.  A new source
with the exact candidate hypotheses and conclusion automatically retires the
corresponding Route-A originality claim.

## Remaining gate obligations

1. Prove and register a named actual-posterior Route-A theorem whose physical
   image tail discharges the real-valued whole-law `htail` premise, preferably
   for one finite certified allocation first; replay its trusted boundary.
2. Add the matching human-readable theorem/proof section, with every
   certificate retained as a hypothesis.
3. Rerun the table line by line against that exact declaration, recording
   source page/theorem identifiers and all four directions.
4. Run a direct source search for fixed-observation, countable nonproper,
   positive-dimensional fibre posterior limits; keyword absence is not a
   priority certificate.
5. Keep status `candidate_not_yet_promoted` until the theorem, manuscript,
   and source replay agree.  Do not claim `first`, `new`, or journal rank.
