# R7 physical-coordinate composition inventory (updated 2026-09-23)

## Verified physical layer

The literal manuscript pair `(x,y)`, raw density, product-Lebesgue reference,
and coordinate

```text
(x,y) ↦ ((x², sign x), a_beta(x)y / exp(-L))
```

are now registered in `R7ScalarPhysicalPosteriorObjects20260923.lean`. The
following formerly open items are **passed**:

| Item | Registered conclusion |
| --- | --- |
| raw/prior identification | `scalarPhysicalPosteriorRawMeasure_eq_scalarPhysicalRawMeasure` |
| finite mass | `scalarPhysicalPosteriorRawMeasure_isFinite`, `scalarPhysicalRawMeasure_isFinite` |
| Fubini normalizer | `integral_scalarPhysicalRawDensity_eq_iterated` |
| positive normalizer | `scalarPhysicalIteratedNormalizer_pos` |
| normalized physical law | `scalarPhysicalPosteriorDensity`, nonnegative with unit product-Lebesgue mass |

Focused and full trusted-boundary replays for these additions are recorded in
`05_execution_ledger.md`. None is a coordinate pushforward theorem.

## Remaining exact theorem

The sole R7 physical-coordinate composition edge is now a branch-aware,
weighted `Measure.map` identity for the normalized density. A correct target
must use a discrete two-branch reference, rather than silently treating the
real-valued `sign x` tag as Lebesgue-distributed. For `t>0`, branch
`σ∈{-1,+1}`, and rescaled normal coordinate
`u = a_beta(σ√t)y / exp(-L)`, the target raw density with respect to
`dt × counting(dσ) × du` is

```text
[1/(2 sqrt(t))] * [exp(-L)/a_beta(σ sqrt(t))]
* phi(σ sqrt(t)) * phi(exp(-L) u/a_beta(σ sqrt(t))) * exp(-u²/2).
```

It has four separate obligations:

1. **passed:** split source measure into `x<0`, `x=0`, `x>0`; the zero fibre
   has raw/normalized measure zero by `R7_ZERO_FIBRE_NULL_BRANCH_EVIDENCE_20260923.md`;
2. apply the checked square Jacobian `(2 sqrt(t))⁻¹` on each nonzero branch;
3. apply the parameter-dependent linear change `y ↦ a_beta(x)y/exp(-L)`,
   retaining its factor `exp(-L)/a_beta(x)`;
4. prove equality for all Borel target sets (or first prove finite indicator
   identities and invoke `map_eq_of_indicator_integral_eq`).

The existing real-sign coordinate remains useful and measurable. For the
measure theorem, a new coordinate with a `Bool`/two-element branch tag is the
recommended representation, followed by a measurable embedding into the
existing real-sign presentation if required. This avoids a false use of
Lebesgue measure on the tag coordinate.

## Disposition

`in_progress_at_branch_aware_weighted_COV`. The previous inventory version is
superseded because its finite-mass, Fubini, and normalization statements are
no longer current. No R7 coordinate-TV, priority, Q2, or submission claim is
made until all four COV obligations are proved.
