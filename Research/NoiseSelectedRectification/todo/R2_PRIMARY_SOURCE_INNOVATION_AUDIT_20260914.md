# R2 primary-source and innovation audit (retry, 2026-09-14)

Status: `local result conventional; global threshold route priority_unverified`.

This is a source and theorem-scope audit for R2.  It does not promote any
R2 statement to an original result and does not change the execution ledger.

## Checked project result

`R2MovingProductSlabFullEvidence.lean` has the kernel-checked theorem
`exists_fullEvidence_ge_noise_pow_of_movingProductSlab`.  At one clean
stratum point, with its compatible Gaussian prior and its explicitly
constructed nonlinear normal-epsilon/tangent-fixed product slab, it yields

```text
c epsilon^normalRank(x) <= Z(epsilon),   0 < epsilon <= epsilon_0.
```

The same scalar floor was already available through the round inverse-cell
route (`P2NSRSLocalEvidenceLower.exists_fullEvidence_ge_noise_pow_rank`).
R2's additional content is the literal product-slab/COV witness, not a new
asymptotic exponent, matching upper estimate, or global statement.

Focused verification re-run during this audit from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabFullEvidence.lean
```

The declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`.

## Primary-source retrieval and comparison

| Source | What was directly verified | Relation to R2 | Verdict |
|---|---|---|---|
| F. Leger and F.-X. Vialard, *A geometric Laplace method*, Pure Appl. Anal. 5 (2023), 1041--1080, DOI `10.2140/paa.2023.5.1041` | Crossref metadata and OpenAlex locations were recovered on 2026-09-14.  OpenAlex identifies the published article and its archived preprint `arXiv:2212.04376` / HAL `hal-03911149`. | It is the closest regular geometric-Laplace/coarea comparator for the normal-rank mechanism. | Do not claim R2's local power floor is first.  The full source PDF could not be retrieved in this run: arXiv reset the connection and HAL returned a verification HTML page.  Thus page/theorem-level subsumption is still **unverified**, even though the local mechanism is plainly conventional. |
| R. Bott, *Nondegenerate critical manifolds*, Ann. of Math. 60 (1954), 248--261, JSTOR `1969631` | Bibliographic primary locator is checked in `manuscript/submission_package/JMAA_REFERENCE_EXPANSION_25.md`. | Supplies the Morse--Bott geometric setting underlying a positive-dimensional regular minimum set. | Background only; it cannot certify an R2 priority claim. |
| Y. Kasahara, *Tauberian theorems of exponential type*, Kyoto J. Math. (1978), DOI `10.1215/kjm/1250522571` | Crossref metadata recovered: author, title, year, DOI, journal. | The transform from a sublevel distribution `V(t)` to a Gaussian/Laplace evidence integral is a Laplace--Stieltjes/Tauberian problem. | Exact asymptotic equivalence or a necessary-and-sufficient regular-variation criterion is a classical Tauberian direction, not a default novelty claim.  The theorem text was not recovered, so no exact implication is asserted. |
| A. M. Stuart, *Inverse problems: a Bayesian perspective*, Acta Numerica 19 (2010), 451--559, DOI `10.1017/S0962492910000061` | Metadata and use in the manuscript bibliography were previously checked. | Establishes the Bayesian inverse-problem setting, not the R2 local finite-dimensional lower bound. | Baseline only. |

The downloaded primary PDF required for a page/theorem table remains an
open retrieval task.  Metadata, search snippets, and an article title do not
pass the project's source gate for a `first` assertion.

## Mathematical judgement

The implication

```text
regular rank-r zero set + positive local density
    => Z(epsilon) = Omega(epsilon^r)
```

is a standard local Laplace/coarea consequence.  Closing R2's remaining
same-radius sublevel bridge would make the local witness cleaner and would
be useful in a formalization appendix, but would still not make this
implication a credible Q2-paper main novelty.

Likewise, the abstract comparison

```text
V(a epsilon) >= c epsilon^q
    => Z(epsilon) >= exp(-a^2/2)c epsilon^q
```

is an elementary kernel lower bound; the reverse shell direction is an
Abelian estimate.  A full equivalence needs additional hypotheses and falls
in classical Tauberian territory.

## A sharper nonproper research candidate

Use the explicit smooth family

```text
F_beta(x,y) = exp(-beta x^2) y,       beta > 0,
```

under the independent standard Gaussian prior on `(x,y)`.  Its zero fibre
is the regular noncompact line `y = 0`, but its normal derivative becomes
arbitrarily small at infinity.  Integrating the `y` variable exactly gives

```text
Z_beta(epsilon)
  = integral_R phi(x) / sqrt(1 + exp(-2 beta x^2)/epsilon^2) dx,
```

where `phi` is the standard Gaussian density.  The natural transition occurs
at `beta = 1/2`:

| Regime | Candidate asymptotic scale | Meaning |
|---|---|---|
| `0 < beta < 1/2` | `epsilon` | The local normal coefficient `phi(x) / exp(-beta x^2)` is integrable along the fibre. |
| `beta = 1/2` | `epsilon sqrt(log(1/epsilon))` | The local coefficient is critical; an expanding portion of the fibre contributes at leading order. |
| `beta > 1/2` | `epsilon^(1/(2 beta)) / sqrt(log(1/epsilon))` | The Gaussian-prior tail and vanishing normal derivative compete; remote near-level points dominate the regular local `epsilon` scale. |

All three rows, including the exact critical and supercritical constants, now
have a conventional proof audit in
`R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`.  The asymptotic proof is not
yet Lean formalized; the companion Lean module checks only its phase-threshold
algebra.  This still does not establish novelty, a general nonproper theorem,
or a manuscript-ready literature comparison.

This family strengthens the already kernel-checked obstruction
`P1EscapedNearLevelObstruction.lean`, whose `escapedForward(x,y) =
exp(-x^2)y` proves a regular noncompact zero fibre and arbitrary small
residual outside every fixed normal strip.  That existing fact proves no
evidence asymptotic.  The `F_beta` programme asks the sharper question of
which global evidence scale actually results.

## Publication gate and next atomic tasks

The candidate can become a paper lead only after all four items hold:

1. Prove the complete three-regime theorem, including the exact critical
   coefficient and a rigorous two-sided supercritical asymptotic.
2. Identify a theorem-level primary source table for noncompact
   Morse--Bott/Laplace integrals and singular-learning/RLCT asymptotics.
   If it subsumes this family, retire the family as a novelty lead.
3. Generalize from the model only if the hypotheses are independently
   verifiable: a one-dimensional normal scale `a(x)` with quantified
   Gaussian-tail distribution.  Do not state an arbitrary nonproper
   coarea theorem.
4. Formalize the exact Gaussian `y`-integration and the elementary lower
   regime first.  Treat the asymptotic saddle analysis as a conventional
   manuscript proof until its Lean dependencies are complete.

The immediate R2 implementation task has now been completed in
`R2MovingProductSlabJointSublevel.lean` and packaged by
`R2CleanStratumLocalSublevelPower.lean`: the same moving product slab lies
inside the inverse-residual sublevel and the certified COV/density cell, and
gives a local actual-prior rank-power lower bound. It remains a local lemma,
not the above global phase transition or a novelty claim.
