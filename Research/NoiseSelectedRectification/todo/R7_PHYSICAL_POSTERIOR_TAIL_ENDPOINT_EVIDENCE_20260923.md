# R7 literal physical posterior omitted-head endpoint — 2026-09-23

## Scope

`R7SelectedRootPhysicalPosteriorTailEndpoint20260923.lean` closes the
normalization step for the literal scalar R7 physical posterior and its
selected-root head **as a posterior-set mass statement**.

For nonnegative `T n`, at the critical exponent it proves

\[
 \bigl[\Pi_n(H_n^c)\bigr]_{\rm toReal}
 =\frac{\int_{(T_n,\infty)}\!\operatorname{criticalActualIntegrand}(n,t)\,dt}
 {K(n,1/2)}.
\]

Here `\Pi_n` is the already constructed normalized physical posterior and
`H_n` is the literal physical selected-root head.  The proof composes the
literal raw physical tail/equation-(49) identity with the exact physical
normalizer scale.  It also proves that this omitted posterior probability
tends to zero along nonnegative selected critical roots, using the existing
critical tail decay and the already proved eventual lower bracket for `K`.

## Checked objects

- `scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_raw_div_normalizer`
- `scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K`
- `tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero`

## What remains open

This is not an `L¹` or total-variation theorem between the full posterior and
`r7SelectedRootPhysicalCandidateMeasure`.  That candidate is separately
normalized by the head mass, while the posterior uses the global normalizer.
The remaining concrete task is to place both laws as densities against the
same physical reference measure and prove their exact normalized-head
`L¹` identity (expected TV value: the omitted posterior mass).  No theorem in
this evidence record asserts that identity or a `physicalDensityTV` limit.

## Verification

- `lake env lean Research/NoiseSelectedRectification/R7SelectedRootPhysicalPosteriorTailEndpoint20260923.lean`
- `lake build FlowAArchitectureProofs` — passed, 9,729 jobs.
- trusted boundary — 13,864 VPSP declarations; no `sorry`, custom axiom, or
  opaque source.
- coverage — 531 cited / 1,079 local / 0 missing / 0 uncovered.
- snapshot: `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_r7_posterior_tail_endpoint.json`
  (`sha256:7cbe45f1aec7db1f05a72280a6f7129f65b94e0a9cbf61df2c4a5b9457d95039`).
