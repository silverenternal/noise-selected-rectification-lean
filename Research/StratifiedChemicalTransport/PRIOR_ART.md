# Stratified Brenier–Monge Prior-Art Ledger

Status: theorem-level first pass complete on 2026-08-03. This ledger is a
novelty gate, not a claim that the literature search is exhaustive.

## Question and search protocol

The reviewed question is whether stratumwise absolute continuity on a
variable-dimensional Whitney-stratified length space, plus an intrinsic
incidence condition, forces every quadratic optimal plan to be Monge on a
finite collection of stratum-transition cells.

Searches were run on arXiv, publisher pages, author repositories, and the MPI
preprint repository using combinations of `Brenier Monge metric measure`,
`essentially nonbranching optimal maps`, `CAT(0) optimal transport`,
`Alexandrov optimal map`, `stratified Monge Kantorovich`, `orbifold RCD`, and
`non-constant dimension CD`. Included sources had to state an existence,
uniqueness, multigraph, or obstruction theorem relevant to the exact question.
The theorem text, rather than the title or abstract alone, was checked for the
entries below. Recent unrefereed preprints are labelled as such.

## Exact theorem comparison

| Source | Exact result used | Source regularity | Geometry / cost | Conclusion | Relation to SBM |
|---|---|---|---|---|---|
| Brenier (1991), Theorems 1.1–1.2 | Polar factorization and monotone rearrangement in Euclidean space | Source base measure equivalent to Lebesgue; polar factorization also assumes the map does not send positive mass to a Lebesgue-null set | Euclidean convex-gradient structure, quadratic pairing | Unique monotone rearrangement; nondegenerate maps factor through it | `prior_stronger` on Euclidean full-dimensional sources, but not a stratified theorem |
| McCann (2001), Theorems 8–9 | On a connected compact boundaryless (C^3) Riemannian manifold, μ≪vol and arbitrary ν give a unique quadratic optimal map (T(x)=\exp_x[-\nabla\phi(x)]) a.e. | Global absolute continuity of the source with respect to volume | Squared Riemannian distance | Unique optimal map / plan | `prior_stronger` on smooth manifolds; singular source strata are excluded |
| Bertrand (2008), Theorem 1.1 | Finite-dimensional Alexandrov space with curvature bounded below, compactly supported μ₀≪Hausdorff measure | Global AC with respect to the ambient Hausdorff measure | Squared intrinsic distance | Every optimal plan is a unique Borel graph | `prior_stronger` for this singular but fixed-dimensional class |
| Cavalletti–Huesmann (2015), Assumption 1 and Theorem 2.1 | Proper nonbranching metric-measure space with quantitative noncollapse under contraction; μ₀≪m | Global AC to one reference measure | (h(d)), (h) nondecreasing and strictly convex | Unique optimal plan induced by a map | `prior_stronger` whenever a stratified model satisfies their hypotheses |
| Gigli–Rajala–Sturm (2016), Theorem 1.1 | (RCD^*(K,N)), μ≪m, ν arbitrary in (P_2) | Global AC to the RCD reference measure | Quadratic distance | Unique dynamical plan, induced by a map, concentrated on nonbranching geodesics | `prior_stronger`; it does not cover positive reference mass on several dimensions |
| Kell (2017), Theorem 5.8 and Corollaries 5.9–5.10 | (p)-essentially nonbranching plus a qualitatively nondegenerate reference measure | First marginal AC to that one reference measure | (d^p), (p>1) | Every optimal coupling is a map; under the stated measure condition this is equivalent to good transport behaviour | `identity_gate`: a proposed incidence condition that only recreates these hypotheses is not new |
| Gangbo–McCann (2000), Theorems 2.6 and 3.8, Examples 3.12–3.13 | Surface measure on a strictly convex domain boundary | AC on a hypersurface, but singular to ambient Lebesgue measure | Ambient squared Euclidean distance | The optimal plan can be unique while its support requires two graphs and no Monge map exists | `counterexample` to a universal single-map SBM conclusion |
| Bertrand–Ketterer–Mondello–Richard (2020), Theorem A | Compact iterated-edge stratified space is (RCD(K,N)) iff the regular Ricci and codimension-two angle conditions hold | Natural top-dimensional Riemannian volume | Intrinsic metric-measure geometry | Imports RCD optimal-map theory | `prior_stronger` for conical/orbifold singularities whose singular strata are volume-null |
| Bruè–Semola (2020), Theorem 0.1 | An (RCD(K,N)) space has exactly one regular dimension of positive reference measure | One RCD reference measure | Finite-dimensional RCD | Essential dimension is constant | Shows that RCD theory does **not** model SBM's intended positive mass on several dimensions |
| Ahmadpoor–Moameni (2024 preprint), Theorem 3.1 | AC source on one (n)-layer and AC components on (K) target layers | Stratumwise AC | Differentiable strictly convex (h(x-y)) | Unique optimal plan supported on (K) graphs, generally not one graph | `closest_prior`; already supplies the finite multigraph conclusion for a natural stratified model |
| Li–Magnabosco–Schultz (2024 preprint), Theorems 1.1–1.2 | Proper locally doubling metric-measure space with local metric twist, or locally-uniformly nonbranching space with a densely scattered source | Global AC implies their source condition | General l.s.c. twisted cost, or squared distance | Existence and uniqueness of an optimal map | `unresolved_novelty_threat`: a link condition phrased as metric twist is likely a special case |
| Bërdëllima (2023 preprint), Theorem 5.1 | Locally compact complete CAT(0), finite Hausdorff dimension, positive angles and disintegration regularity a.e. | AC to canonical Hausdorff measure | Squared distance | Unique optimal map | `prior_weaker_status`: relevant conditions, but unrefereed and the positive-angle hypothesis excludes common-stem Y branching |
| Gozlan–Malamut–Ohta (2026 preprint), Theorems 1–2 | Complete separable CAT(0), no source AC required | Arbitrary (P_2) measures | **Weak** OT / convex-order projection | Deterministic Lipschitz first step followed by a generally nondeterministic kernel | `orthogonal`: Brenier–Strassen is not the classical Monge problem, but its deterministic-plus-kernel split supports the corrected SBM architecture |

## Decisive distinctions

1. **Stratumwise AC is weaker than every broad Monge theorem above.** It treats
   a Dirac mass on a zero-dimensional stratum as absolutely continuous with
   respect to ℝ⁰. Such an atom cannot be split by a deterministic map.
2. **Unique point-to-point geodesics are insufficient.** A metric tree is CAT(0),
   yet geodesics to different branches may share a positive initial segment.
   Essential nonbranching and local metric twist control a family of transport
   rays, not merely the number of geodesics between two fixed points.
3. **Dimension drop is not itself an obstruction.** Brenier and McCann allow an
   arbitrary target measure. A full-dimensional AC source can be transported by
   a unique map onto a lower-dimensional target.
4. **Cones and orbifold fixed points are often already covered.** With natural
   top-dimensional volume and suitable curvature/angle bounds they are RCD;
   their singular strata are null. Giving positive source mass to the apex or a
   fixed point changes the measure class and removes that protection.
5. **Plan uniqueness and Monge existence are logically separate.** The
   Gangbo–McCann surface examples have a unique Kantorovich optimizer but no
   single optimal map. Ahmadpoor–Moameni make the resulting multigraph structure
   explicit for finitely many layers.

## M0 identity closure: what is and is not left

The comparison below fixes the quantifiers that matter for the proposed
multigraph route.

| Theory | Object decomposed | Branch conclusion | Weight conclusion | Why it does not prove a new intrinsic SBM theorem |
|---|---|---|---|---|
| Ahmadpoor–Moameni, Theorem 3.1 | A unique optimal plan from one Euclidean `n`-layer to `K` parallel target layers for `c(x,y)=h(x-y)` | Support lies on several maps, with the target-layer count supplying the finite graph bound | Conditional target-layer masses come from the unique plan | Already covers the obvious “one source layer to finitely many target layers” theorem; merely replacing layers by labels is not new |
| Gangbo–McCann, Theorems 2.6/3.8 | Quadratic optimal plan between domain boundaries | Images are normal-collinear; in the uniformly convex regime support is carried by two continuous branches | The unique plan determines branch masses, although either single graph may carry less than full mass | Shows that uniqueness of the plan does not canonically select one branch and that a sharp two-graph phenomenon is classical |
| Kell and Li–Magnabosco–Schultz | The optimal coupling itself | Essential nonbranching plus qualitative nondegeneracy, or local metric twist/local-uniform nonbranching, collapses support to one graph | The conditional is a Dirac mass almost everywhere | Any proposed “link separation” theorem that merely verifies these hypotheses is an application, not a new decomposition theorem |
| Stratified RCD plus Gigli–Rajala–Sturm | Transport for the natural top-dimensional reference measure | One optimal map from an absolutely continuous source | Dirac conditional almost everywhere | The singular strata are reference-null; it does not treat positive mass simultaneously carried by several dimensions |
| CAT(kappa) Brenier–Strassen | Weak-transport projection to a convex-order intermediate measure | A deterministic Lipschitz/Hölder first step | A subsequent Strassen martingale kernel may remain nondeterministic | This is a factorization for weak OT/convex order, not a multigraph decomposition of the classical optimal coupling to the original target |

The finite result formalized here is therefore a **calibration theorem**, not a
novelty claim: for an arbitrary finite incidence relation, the minimal branch
number is both the maximum support-fibre cardinality and the least number of
injective graph colours covering every support fibre, is sharply bounded by
incidence rank, and is at most one exactly in the Monge case (for positive source atoms).
The plan canonically determines the unordered incidence weights. It cannot
canonically label a “first branch” in the presence of a link automorphism; the
balanced two-exit plan is invariant under the fixed-point-free exit swap.

This closes M0. It also blocks promotion to intrinsic disintegration: no result
in the finite layer establishes a theorem beyond the cited continuous
finite-layer and two-graph results.

## Verdict on the current conjecture

The current universal SBM statement is **false as written**. Its measure
hypothesis admits atomic singular strata, and even atomless hypersurface data can
require a multigraph optimal plan. A purely geometric `nonbranching incidence`
condition cannot repair the atomic obstruction.

Two defensible replacements remain:

- **Existing single-map route:** assume one locally doubling, qualitatively
  nondegenerate reference measure, global source AC, and either essential
  nonbranching or local metric twist. This is already substantially covered by
  Kell and Li–Magnabosco–Schultz and has no present novelty claim.
- **Genuinely stratified route:** replace `Monge on transition cells` by a
  finite multigraph or Markov-kernel decomposition, explicitly allowing the
  same source point to feed several target strata. New work would have to prove
  canonical weights, measurability, and sharp link-controlled graph count beyond
  Ahmadpoor–Moameni and Gangbo–McCann.

## N0 finite stability identity gate

The finite branch-stability question has now been separated from the continuous
stratified question. Robinson's 1977 theorem characterizes stability of
finite-dimensional LP primal/dual solution sets under small data perturbations
and supplies norm-controlled solution-set displacement. Transportation-specific
postoptimality work by Arsham (1992) explicitly treats simultaneous perturbation
of supply, demand, and route costs while preserving an optimal basis. Thus a
theorem saying that a strict finite objective/reduced-cost margin preserves an
optimal transportation basis is standard LP sensitivity, not a new stratified
OT phenomenon.

`Formal/FiniteBranchStability.lean` records the exact smallest calibration. The
integral transport polytope with source masses `(2,1)` and target masses `(1,2)`
has exactly two feasible points: a Monge vertex of branch number one and a split
vertex of branch number two. A one-entry cost parameter `τ` gives objective gap
exactly `τ`; its sign uniquely selects the corresponding vertex. An entrywise
perturbation smaller than the gap preserves the selected plan, while every
neighbourhood of `τ = 0` contains costs selecting the two different branch
numbers.

This result is stronger than fixed-support invariance because the support is
derived from the cost-selected optimizer. It is nevertheless fully subsumed as
a finite sensitivity mechanism. The route therefore retires pure-mathematical
promotion at N0. A future restart requires an intrinsic measurable branch
invariant on mixed-dimensional strata which is not a restatement of basis or
reduced-cost stability.

## N1 entropic branch wall identity gate

Cominetti and San Martín (1994) prove exponentially fast convergence of an
exponential-penalty trajectory for finite-dimensional linear programs. Weed
(2018) supplies non-asymptotic exponential bounds with explicit constants and
matching lower bounds for entropic penalization of arbitrary linear programs.
Consequently, exponential suppression of a suboptimal vertex by its objective
gap is established theory.

`Formal/EntropicBranchWall.lean` specializes this landscape without claiming
novelty. For the two exact transport vertices it proves the normalized Gibbs
law, positivity, normalization, relabel invariance, fixed-gap exponential bounds
and zero-temperature limits. It also resolves the singular scaling regime
exactly: if `τ = λ ε`, the weights equal the logistic profile
`(1 + exp(-λ))⁻¹` and its complement for every `ε>0`. At the hard wall the law
is balanced, whereas the hard optimizer indicator is not uniformly continuous.

The result is useful because it distinguishes two limits that a decoder must
not confuse, but it is a two-state instance of known entropic LP geometry. No
non-polyhedral invariant emerged, so N2 is not unlocked.

## Verified primary entrypoints

- [Brenier, *Polar factorization and monotone rearrangement of vector-valued functions*](https://doi.org/10.1002/cpa.3160440402)
- [McCann, *Polar factorization of maps on Riemannian manifolds*](https://doi.org/10.1007/PL00001679)
- [Bertrand, *Existence and uniqueness of optimal maps on Alexandrov spaces*](https://doi.org/10.1016/j.aim.2008.06.008)
- [Cavalletti–Huesmann, *Existence and uniqueness of optimal transport maps*](https://doi.org/10.1016/j.anihpc.2014.09.002)
- [Gigli–Rajala–Sturm, *Optimal maps and exponentiation on finite dimensional spaces with Ricci curvature bounded from below*](https://arxiv.org/abs/1305.4849)
- [Kell, *Transport maps, non-branching sets of geodesics and measure rigidity*](https://doi.org/10.1016/j.aim.2017.09.003)
- [Gangbo–McCann, *Shape recognition via Wasserstein distance*](https://doi.org/10.1090/qam/1788425)
- [Bertrand–Ketterer–Mondello–Richard, *Stratified spaces and synthetic Ricci curvature bounds*](https://arxiv.org/abs/1804.08870)
- [Bruè–Semola, *Constancy of the dimension for RCD(K,N) spaces*](https://arxiv.org/abs/1804.07128)
- [Ahmadpoor–Moameni, *Stratified Monge-Kantorovich optimal transport problems*](https://arxiv.org/abs/2404.13616)
- [Li–Magnabosco–Schultz, *Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*](https://arxiv.org/abs/2410.22567)
- [Bërdëllima, *Existence and uniqueness of optimal transport maps in locally compact CAT(0) spaces*](https://arxiv.org/abs/2303.02082)
- [Gozlan–Malamut–Ohta, *A Brenier-Strassen Theorem on CAT(κ) Spaces*](https://arxiv.org/abs/2607.26671)
- [Robinson, *A Characterization of Stability in Linear Programming*](https://doi.org/10.1287/opre.25.3.435)
- [Arsham, *Postoptimality Analyses of the Transportation Problem*](https://doi.org/10.1057/jors.1992.18)
- [Cominetti–San Martín, *Asymptotic analysis of the exponential penalty trajectory in linear programming*](https://doi.org/10.1007/BF01582220)
- [Weed, *An explicit analysis of the entropic penalty in linear programming*](https://proceedings.mlr.press/v75/weed18a.html)

## Search limitations

- The 2023–2026 CAT and stratified papers above include unrefereed preprints;
  their statements are recorded but not promoted to established consensus.
- This pass did not exhaust the algebraic-variety Monge–Ampère literature,
  because the present conjecture already fails at map existence.
- No novelty survives yet. Any future theorem must be compared against the full
  local-metric-twist and finite-multigraph hypotheses, not only against RCD.
