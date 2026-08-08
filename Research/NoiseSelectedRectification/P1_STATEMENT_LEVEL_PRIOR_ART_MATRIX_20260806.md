# P1 statement-level prior-art matrix

Status: **active novelty gate for the P1 route.**  This file is not a
literature review.  It is a theorem-statement mismatch table used to decide
whether the current P1 route still has an independently claimable
mathematical contribution.

## Candidate P1 claim under review

The only active claim is:

> For small Gaussian residual noise in nonlinear inversion, prove actual
> normalized posterior-law convergence on nonproper, countably stratified
> clean fibres with variable normal codimension, including minimum-codimension
> selection, normal-Gram/Fixman-type weights, bounded-Lipschitz observables,
> and a sharp escaping-mass obstruction when the global geometric/tightness
> condition fails.

The claim is **not** the coarea formula, not the Fixman factor, not a regular
constraint sampler, not a single explicit witness, and not the existence of a
dynamic plan.

## Theorem-number matrix status

Current theorem-level matrix artifact:

- `P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md` (2026-08-06): hypothesis/conclusion mismatch table with final author-year citations against the exact target statement in `P1_EXACT_THEOREM_TARGET.md`.

## Statement-level comparison

| Comparator | What it covers | Why it does not yet subsume P1 | What P1 must not claim |
|---|---|---|---|
| CoCoS / co-area correction sampling, Xu et al. 2026 | Hard-constraint residual posterior correction for stochastic-interpolant sampling; regular co-area/Fixman correction under full-rank constraint hypotheses. | Does not provide a posterior-law theorem for nonproper countable fibres with variable codimension competition or escaping sharpness. | “Coarea correction in a generative sampler” is not new.  P1 may only cite it as regular-constraint baseline. |
| Cottom--Olsson 2026 Gaussian residual posterior limit | Gaussian penalty limit around a nonsingular constrained state or unique graph; assumes outside-tube control, scaled dominated convergence, and denominator conditions. | P1’s opportunity is to derive the countable tail/DCT/denominator from intrinsic fibre geometry and handle multiple strata, not to restate a graph theorem. | Do not assume a summable chart envelope or denominator and then call the result new. |
| Manifold lifting / co-area posterior, JRSS B 2023 | MCMC on regular constraint manifolds using the co-area posterior with full-rank Jacobian. | It operates on a smooth regular manifold, not on a singular value with countably many noncompact components and competing codimensions. | Do not present regular manifold posterior density as an original P1 coefficient. |
| Léger--Vialard / geometric Laplace style regular graph results | Local geometric Laplace expansion near a regular graph or manifold with a controlled tube and energy gap. | Does not assemble actual finite-noise posterior laws across countably many nonproper, variable-codimension strata. | A one-chart local normal expansion is infrastructure, not the paper. |
| Minea--Paltanea countable Laplace extrema | Countably many maxima can leave a residual/tail term in Laplace asymptotics. | Supports the need for global tail control but does not give posterior-law convergence on clean embedded strata, normal-Gram mixtures, or bounded-Lipschitz observables. | Escaping mass alone is not a standalone broad theorem.  It is P1 sharpness. |
| Watanabe singular learning theory / RLCT | Broad singular statistical asymptotics using resolution and RLCT in large-sample Bayesian learning. | Different asymptotic object: large-sample statistical learning and zeta/RLCT, not fixed observation small-residual-noise actual posterior law on a specified nonproper fibre. | Do not claim P1 discovers singular posterior concentration in general. |
| Classical Federer/coarea/disintegration infrastructure | Coarea, Hausdorff measures, normal Jacobians, and measurable disintegration. | These are tools.  P1 only becomes new if it combines them with countable nonproper tail, physical allocation, variable codimension selection, and actual posterior normalization. | Coarea/Fixman coefficients are not novelty. |

## Current P1 assets that survive the matrix

1. **Lean-certified concrete positive witness.**
   `P1PeriodicMixedCodimensionPublicationTheorem.lean` gives a nonproper
   mixed-codimension model with actual posterior-law statements.  This proves
   the phenomenon is non-vacuous but remains witness-level.

2. **Lean-certified escaping sharpness.**
   The escaping posterior package proves actual probability-measure
   non-tightness.  This is the failure mode that makes a global condition
   mathematically necessary.

3. **Narrowed certified-atlas theorem class.**
   `P1CertifiedPhysicalAtlasTheorem.lean` now turns a supplied certified
   physical atlas into actual pushed posterior probability laws and
   bounded-Lipschitz convergence.  It derives allocated-tail summability from
   one geometric certificate.  In static atlas classes it derives the
   least-index allocation and, for the constant-one observable, denominator
   convergence from the same actual reassembly.

These assets are enough for a real proof route, but not enough for the broad
P1 theorem until the geometric inputs are constructed from a nonlinear fibre
class.

## Kill criteria

The P1 route must be downgraded to conditional/formalized examples if the
final statement does any of the following:

1. assumes a countable `Summable` chart envelope instead of deriving it from
   one intrinsic geometric field;
2. assumes the full denominator convergence separately when the constant-one
   observable can be reassembled through the same atlas;
3. hides allocation or cross-stratum incidence in an unspecified `Prop` that
   can change the leading coefficient;
4. reduces to a single regular manifold, full-row-rank fibre, unique graph,
   or fixed finite set of Morse--Bott components;
5. proves only selected/core posterior convergence while ignoring the actual
   finite-noise posterior measure and literal complement.

## Required novelty package before submission

The paper package must include:

1. a precise theorem statement for a nonproper countably stratified class;
2. a proof that the displayed `G_q` or equivalent geometry derives tail/DCT
   and not merely records them;
3. an allocation/trace lemma showing least-index or physical tube allocation
   does not alter the leading coefficient;
4. denominator calibration from the constant-one observable plus a separate
   positivity/nonzero argument;
5. the periodic mixed-codimension positive witness;
6. the escaping non-tight posterior sharpness theorem;
7. this matrix, expanded with theorem numbers and final author-year
   citations.

Until all seven items exist, the correct claim is: **P1 is a strong active
theorem route with certified witnesses and a narrowed conditional theorem
class, not yet a finished general theorem.**

## Source links used for this gate

- Xu et al., CoCoS / co-area correction sampling:
  <https://arxiv.org/abs/2606.04804>
- Cottom--Olsson Gaussian residual posterior limit:
  <https://arxiv.org/html/2606.09594v1>
- Manifold lifting / co-area posterior:
  <https://discovery.ucl.ac.uk/id/eprint/10169057>
- Léger--Vialard geometric Laplace theorem:
  <https://doi.org/10.2140/paa.2023.5.1041>
- Minea--Paltanea countable Laplace extrema:
  <https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf>
- Watanabe singular learning theory overview:
  <https://arxiv.org/abs/2211.10049>
