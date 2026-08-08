# P1 theorem-level prior-art comparator matrix

**Status: O0 provisional-selection kill-test record, updated 2026-08-05.**
This is a hostile comparison of the precise target in
P1_EXACT_THEOREM_TARGET.md. A mismatch is not a novelty finding. A source not
yet read at theorem level is marked unresolved rather than different. O0
permits work on the target; O4, after the final theorem statement exists,
remains the only final adversarial literature gate.

## Candidate under test

P1 concerns a nonlinear finite-dimensional Gaussian inverse problem at a
single observation y. Its exact fibre is a noncompact countable disjoint union
of clean embedded strata, possibly with different normal codimensions. The
candidate conclusion is bounded-Lipschitz convergence of the complete
normalized posterior law to the minimum-normal-codimension mixture, with
Banach-observable corollaries. The claimed new input, if it exists, is an
intrinsic Gaussian-weighted tube-complexity condition which supplies the
simultaneous envelope and a genuine escaping-mass counterexample when global
tightness is removed.

## Comparator matrix

| Source and exact scope to read | Assumptions/conclusion relevant here | Relation to P1 | O0 verdict and required check |
|---|---|---|---|
| A. M. Stuart, *Inverse problems: a Bayesian perspective* (Acta Numerica 2010), Theorems 2.3--2.5 | Finite-dimensional small-noise posterior limits for a unique nonlinear solution and for linear Gaussian over/underdetermined systems. The underdetermined limit is a Gaussian measure on an affine hyperplane. | Does not state a nonlinear, countably stratified singular fibre theorem, mixed codimensions, or a tube-complexity criterion. It is a direct threat to any claim that merely says “a Gaussian prior survives on an underdetermined set”. | **Not a subsumption on the displayed P1 statement.** Quote the precise theorem hypotheses in the draft and explicitly exclude linear/affine fibres from the claimed advance. |
| J. Cottom and E. Olsson, *Constraint residuals, graph posteriors, and determinant-corrected full-space targets in Bayesian inverse problems* (arXiv:2606.09594, 2026), Assumption 2 and Theorem 1 | **Read at theorem level.** In a finite-dimensional parameter–state model it assumes a unique (C^1) solution graph (u=G(\theta)), nonsingular state Jacobian, uniform local residual coordinates, an explicitly assumed outside-tube decay, dominated convergence after residual scaling, and finite nonzero limiting constants. It proves weak convergence of the naive residual-penalty marginal to the coarea-weighted residual target; determinant-corrected penalties instead target the graph lift. | This directly covers P1's one-regular-graph special case and exposes the same scalar/test complement split. It does not state a countable nonproper union of clean strata, mixed normal codimensions, a minimum-codimension competition theorem, or a geometric complexity condition which *derives* its tail/domination hypotheses. | **Serious non-subsuming comparator, not a novelty certificate.** The P1 limit must be called a residual posterior with its (\pi/J\) coarea weight, never silently a graph-lifted reduced posterior. Any final P1 theorem must state a genuine extension from this source's supplied dominated tails to countably many nonproper clean charts and compare the two directions theorem-by-theorem. If its assumptions can be verified from P1 after a finite-to-countable reduction, P1 must be narrowed or retired. |
| Minea--Paltanea, *Laplace’s method for the case of a countably infinite set of global maximum points* (2015), Theorem 1 | **Read at theorem level.** It assumes a compact interval and a countable strictly ordered sequence of isolated interior maxima accumulating at one endpoint, each with negative second derivative.  If the scaled scalar integral has a finite limit, the local coefficient series is summable and the normalized expansion for every continuous test contains both the countable local sum and a nonnegative endpoint term `B f(b)`; conversely, a summability-plus-tail condition supplies existence of the scalar limit. | It proves exactly why a coefficient sum alone is insufficient: an accumulation region can retain residual mass.  P1's tubes are noncompact positive-dimensional strata in a Gaussian posterior rather than isolated compact-interval maxima, but any P1 theorem must play the role of `B=0` with an intrinsic global condition. | **Not a subsumption, but a verified sharpness comparator.** The existing escaping posterior witness is now positioned as the posterior analogue of the `B` obstruction.  A P1 paper must prove—not assert—that its tube-complement estimate is a genuine geometric `B=0` condition. |
| A. Barbe, *Approximation of Integrals over Asymptotic Sets with Applications to Probability and Statistics* (2003), Theorem 5.1 and Corollary 5.3 | **Read at theorem level.** Theorem 5.1 is an asymptotic for `∫_A exp(-I)` as a family of sets `A` moves away with `I(A)→∞`; it assumes a smooth relevant boundary, a fixed-dimensional dominating manifold `D_A`, and detailed normal-flow, curvature, gradient, and tail hypotheses (5.1–5.13).  Corollary 5.3 additionally assumes weak convergence of rescaled weighted `D_A` measures (5.18) plus scale controls (5.19–5.20), then gives weak-* convergence of a *rescaled* conditional distribution. | The roles are genuinely different.  P1 fixes an observation and takes Gaussian noise to zero around a fixed nonlinear fibre; it allows a countable nonproper union of clean strata of competing codimension and must derive its limiting weights.  Barbe studies a moving tail set and, for its law conclusion, assumes convergence of the rescaled dominating-manifold measure. | **Verified non-subsumption of the displayed P1 target, not a novelty certificate.** `P1 → Barbe` is false as stated because P1 has no moving far-away set; `Barbe → P1` is false as stated because it does not provide a fixed-fibre countable-stratum Gaussian posterior theorem; neither conclusion implies the other without a new reduction.  The manuscript must cite this distinction and may not describe its own weighted mixture as if it were Barbe's assumed (5.18). |
| K. X. Au, M. M. Graham and A. H. Thiery, *Manifold lifting: scaling MCMC to vanishing noise* (JRSS B 2023), §3, equations (3.3)–(3.4) | **Read at source-text level.** It augments the parameter by a noise variable and conditions the extended density on `C(theta,eta)=F(theta)+sigma(theta)eta-y=0`.  Its displayed co-area identity assumes `C` is `C^1` with full-rank Jacobian almost everywhere, and gives the conditional density `mu(q) det(DC(q) DC(q)^T)^(-1/2) dH` on one regular lifted manifold.  In its model, the `sigma(theta) I` block makes that constraint regular when the noise scale is positive.  Its stated theorems concern equivalence of lifted and original continuous-time Hamiltonian dynamics, not a small-noise posterior-limit theorem. | This is an exact regular co-area baseline and directly confirms the local `pi/J` type factor after an **augmented, positive-noise** regularization.  It neither treats the unaugmented fixed residual `F(x)-y` at zero noise nor proves convergence for countable nonproper clean fibres, rank competition, or a geometric condition deriving tail control. | **Verified non-subsumption for the displayed P1 target, not a novelty certificate.** Cite it for the regular lifted co-area construction; do not describe the co-area factor, lifted manifold, or local normal geometry as new.  The previous “check its appendix for a singular extension” task is closed: the supplied source's formal results are dynamical equivalences under the regular lifted constraint. |
| Watanabe, *A Singular Limit Theorem in Statistical Learning Theory* and singular-learning resolution results | The checked theorem assumes a statistical model with a compactly supported prior and an empirical random Hamiltonian. It resolves an analytic loss to normal crossings and derives asymptotic generalization/training errors through birational invariants and a renormalized posterior. | It is not a fixed-observation nonlinear Gaussian inverse problem, does not use a nonproper countable clean fibre, and its displayed conclusion is not bounded-Lipschitz convergence of the original posterior measure. It is nevertheless a serious warning that singular posterior normalization is a mature subject. | **No direct subsumption established.** A P1 paper must explicitly distinguish its deterministic small-observation-noise scaling and noncompact geometry from empirical large-sample singular learning; it must also cite the renormalized-posterior construction rather than claim generic singular-posterior novelty. |
| V. Spokoiny, *Dimension free non-asymptotic bounds on the accuracy of high dimensional Laplace approximation* (2022 preprint) | Gives total-variation accuracy bounds for a Gaussian Laplace approximation in nonlinear inverse problems under a localized effective-dimension regime. | This is a direct warning against presenting “posterior-law convergence under a Gaussian prior” as novel. Its advertised target is a local Gaussian approximation around a mode, not a countable noncompact clean fibre with rank competition. | **Unresolved at theorem level.** Before any P1 manuscript, read the exact identifiability/localization hypotheses and prove or refute their compatibility with the P1 class. |
| M. Helin and R. Kretschmann, *Non-asymptotic error estimates for the Laplace approximation in Bayesian inverse problems* (Numerische Mathematik 2022), Assumptions 3.1--3.3 and Theorem 3.4 | **Read at theorem level.** Its finite-dimensional observation model is square, `G : R^d -> R^d`.  It assumes that the scaled negative log posterior has a **unique global minimizer** with positive-definite Hessian, global uniform third-derivative bounds, and a global quadratic lower bound about that minimizer.  Theorem 3.4 then bounds total variation from one Gaussian Laplace approximation. | P1 has a non-isolated countable union of exact minimizers, potentially different normal codimensions, and no global quadratic lower bound around one MAP.  Thus Helin--Kretschmann is a stringent local-single-mode comparator, not a supplied theorem for P1's branch-mixture law. | **Verified non-subsumption at the displayed assumption level, not a novelty certificate.** P1 must not advertise a generic ``posterior Laplace'' result or reuse a one-MAP remainder argument.  A quantitative P1 remainder needs a separate comparison with their theorem rather than an assertion that multi-branch geometry automatically invalidates it. |
| F. Léger and F.-X. Vialard, *A Geometric Laplace Method* (Pure and Applied Analysis 2023), Assumption 2.1 and main Laplace theorem | **Read at theorem text.** It takes domains `X,Y` of the same Euclidean dimension and assumes that the whole zero set is one `C^3` graph `(x,y(x))`, with `y` a diffeomorphism onto its image; a uniform target-ball radius; `C^6` regularity on that tube; and a uniform quadratic lower bound inside plus a positive energy gap outside.  For `r ∈ L^1_x W^{4,∞}_y ∩ L^1`, it gives a quantified first-order expansion of the normalised integral, including geometric and boundary terms.  Its stated measure interpretation is a distributional expansion supported on that graph. | This fully covers the local, constant-codimension, graph-normal Laplace component that P1 would otherwise risk rebranding.  It does not state a fixed residual on one ambient parameter space with a countable nonproper union of distinct clean strata, variable normal codimensions, a minimum-codimension competition law, or a bounded-Lipschitz posterior limit whose global tightness is derived from an intrinsic countable-atlas condition.  Its uniform tube and exterior gap are assumptions. | **Verified non-subsumption at the displayed theorem level, not a novelty certificate.** P1 must cite it for any one-graph normal expansion and cannot claim the local `π/J` factor or Gaussian normalisation as new.  Only a theorem that genuinely derives countable physical allocation and tightness, then proves the variable-codimension posterior law, could remain distinct.  Re-run this comparison against the final exact P1 statement in O4. |
| Classical co-area/tube formula and Morse--Bott Laplace expansions | Smooth full-rank constraints or finite/compact nondegenerate critical manifolds yield local normal Gaussian factors. | These provide P1's one-chart lemma, not the countable global tightness theorem. | **Covered local input.** The final paper must cite rather than rebrand these steps; P1's only possible contribution is the global nonproper countable assembly and sharpness. |
| Countable dominated convergence/Tannery | A supplied summable majorant converts branchwise limits to a sum limit. | Exactly covers the existing Lean selector modules once a common envelope is supplied. | **Covered.** Any P1 proof which assumes a summable branch majorant is killed as non-original. |

## Exact literature tasks before P1 is selected

1. **Completed theorem-text read:** Barbe's Theorem 5.1 and Corollary 5.3 are
   now recorded above.  The remaining mathematical task is to test whether an
   augmentation of the P1 likelihood converts it into Barbe's
   moving-set geometry. Record four implications: P1 hypotheses -> Barbe
   hypotheses; Barbe hypotheses -> P1 hypotheses; Barbe conclusion -> P1
   bounded-Lipschitz law; P1 conclusion -> Barbe conclusion. Each implication
   must be marked proved, false by an example, or unresolved.
2. Read the theorem-level small-noise posterior result in Stuart and the
   singular-posterior results in Watanabe. The checked compact-support,
   empirical-Hamiltonian singular-limit theorem is not a direct subsumption;
   retain the task of checking any later result that treats deterministic
   nonlinear Gaussian observation noise on noncompact parameter spaces.
3. Follow citations from Minea--Paltanea for countable maxima and from the
   co-area/manifold-lifting literature for noncompact or stratified
   extensions. Search terms alone are insufficient.
4. Locate a source that either proves or disproves a posterior-law limit on a
   noncompact countable union of positive-dimensional strata. If found, add it
   before doing new Lean work.
5. **Partially completed:** Helin--Kretschmann Assumptions 3.1--3.3 and
   Theorem 3.4 have now been read and recorded above.  Read the theorem
   statement and exact identifiability/localization assumptions of Spokoiny;
   then compare both sources against any *quantitative* P1 remainder.  Their
   existence means that P1 must be positioned as a nonproper countable-fibre
   theorem, not as a generic posterior-Laplace result.
6. **Completed theorem-text read:** Léger--Vialard's exact graph, uniform
   tube, regularity, exterior-gap, and test-density assumptions are recorded
   above.  Its quantified first-order formula is a mandatory comparator for
   every local normal-coordinate expansion.  O4 must still compare the final
   P1 statement line-by-line and cannot elevate this displayed mismatch into
   a novelty finding.
7. **Completed source-text read:** Au--Graham--Thiery §3's displayed
   co-area construction is an augmented positive-noise full-rank constraint
   identity, while its formal theorems are continuous-time lifted-dynamics
   equivalences.  It is therefore a mandatory regular baseline but does not
   establish the P1 fixed-residual, countable-nonproper, variable-codimension
   posterior limit.  Recheck this line against the final theorem statement in
   O4 rather than treating the mismatch as proof of originality.
7. **New hard gate (2026-08-05):** compare the finished P1 theorem against
   Cottom--Olsson Assumption 2/Theorem 1.  The manuscript must say which
   target is being approximated (residual/coarea versus graph lift), and must
   exhibit a countable-nonproper P1 example outside the source's unique-graph
   hypothesis.  The submission package must not claim novelty merely because
   its tail condition is written geometrically.

## 2026-08-05 hostile query log

A fresh targeted search for “countably infinite Laplace maxima posterior
asymptotics”, “noncompact countable clean strata small-noise posterior”, and
“singular Gaussian inverse problem noncompact fibre” returned Minea--Paltanea
and standard local/linear inverse-problem literature, but no source whose
displayed result can be read as the target P1 posterior-law theorem. This is
**not** a novelty result: it only confirms that the direct-nonproper-fibre
search in task 4 remains open. The search did surface Helin--Kretschmann's
finite-dimensional posterior-Laplace work again, reinforcing the requirement
to exclude a merely local, mode-based claim.

## Selection decision

P1 is **provisionally selected for O1 only**, not certified original.  The
Minea--Paltanea and Barbe theorem-text kill gates have been completed: the
former isolates the residual-mass danger and the latter gives a nearby but
structurally distinct moving-set law.  Neither is a license to claim novelty.
The final theorem still requires a hostile search for a direct nonproper
countable-fibre result and a comparison with the exact finished statement.
If either Barbe or singular-learning theory subsumes the final displayed
statement, the project must:

1. stop calling P1 an independent theorem;
2. retain the verified radial formalization as an application/validation
   record; and
3. either prove a sharp geometric necessity statement not present there or
   select P2 under its own comparator matrix.

## Sources

- A. M. Stuart, [Inverse problems: a Bayesian perspective](https://web.stanford.edu/class/ee378a/REFS/stuart.pdf), Section 2.3 and Theorems 2.3--2.5.
- B. Minea and E. Paltanea, [Laplace’s method for the case of a countably infinite set of global maximum points](https://rms.unibuc.ro/bulletin/pdf/58-1/articol_7.pdf), Theorem 1.
- A. Barbe, [Approximation of Integrals over Asymptotic Sets with Applications to Probability and Statistics](https://arxiv.org/abs/math/0312132), Theorem 5.1.
- [Manifold lifting: scaling MCMC to vanishing noise](https://academic.oup.com/jrsssb/article/85/3/757/7137399).
- S. Watanabe, [Algebraic Geometry and Statistical Learning Theory](https://doi.org/10.1017/CBO9780511800474).
- S. Watanabe, [A Singular Limit Theorem in Statistical Learning Theory](https://www2.math.kyushu-u.ac.jp/~hiroshima/w2009nov.pdf).
- V. Spokoiny, [Dimension free non-asymptotic bounds on the accuracy of high dimensional Laplace approximation](https://arxiv.org/abs/2204.11038).
- M. Helin and R. Kretschmann, [Non-asymptotic error estimates for the Laplace approximation in Bayesian inverse problems](https://link.springer.com/article/10.1007/s00211-021-01266-9).
- F. Léger and F.-X. Vialard, [A Geometric Laplace Method](https://doi.org/10.2140/paa.2023.5.1041).
- J. Cottom and E. Olsson, [Constraint residuals, graph posteriors, and determinant-corrected full-space targets in Bayesian inverse problems](https://arxiv.org/abs/2606.09594), Assumption 2 and Theorem 1 (preprint; theorem-level comparison completed on 2026-08-05).

The source list is deliberately incomplete. O0 only licenses the provisional
selection of P1 for proof work; the final O4 publication gate still requires
a theorem-by-theorem comparison of the *finished* statement, not confidence
from keyword search.
