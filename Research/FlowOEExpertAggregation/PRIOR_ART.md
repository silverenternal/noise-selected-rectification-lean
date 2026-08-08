# SBVC Prior-Art and Assumption Ledger

Status: theorem-level first pass, searched 2026-08-03.  This ledger is a
novelty gate, not a claim that the literature search is exhaustive.

## Search protocol

Search families were projected dynamical systems, prox-regular normal-cone
inclusions, stratified-domain invariance, Filippov--Ważewski relaxation,
zero-noise selection, and Mosco stability.  A work is treated as subsuming SBVC
only when its state space, feasible-set regularity, solution notion,
approximation operator, and convergence conclusion all match.  Abstract-only
matches remain `unresolved_match`.

Reproducible query families (web/arXiv/publisher search, 2026-08-03) were:

- `projected dynamical systems irregular non-Euclidean prox-regular uniqueness`;
- `stratified differential inclusion flow invariance essential velocity`;
- `Filippov Wazewski relaxation locally Lipschitz compact interval`;
- `zero noise selection nonunique ODE Peano phenomenon`;
- `Mosco convergence projected dynamics normal cones prox-regular`;
- `smooth approximation singular constraint projected dynamics branch`.

Included sources had a primary paper/preprint or publisher record and a theorem
whose assumptions could be compared.  Secondary summaries were used only to
find primary records.  Works about unconstrained switching, PDE viscosity with
no trajectory-selection statement, or smooth manifolds without singular
branching were excluded from the close-match table.

## Closest verified theorems

| Source and exact result | Hypotheses actually used | Conclusion | Relation to SBVC |
|---|---|---|---|
| Cojocaru & Jonker (2004), main existence/uniqueness result | Hilbert space; nonempty **closed convex** constraint; Lipschitz ambient vector field | The projected discontinuous field has a unique integral curve remaining in the constraint | `prior_stronger` on convex sets, but excludes every branching example used here |
| Hauswirth, Bolognani & Dörfler (2021), Thm. 4.2 | Locally compact subset of finite-dimensional Euclidean space; locally bounded field; locally weakly bounded metric | Local existence of a **Krasovskii** solution | `prior_stronger` for existence on irregular sets, but not uniqueness or canonical approximation selection |
| Hauswirth et al., Thm. 5.3 | Clarke-regular set; continuous field and continuous metric | Krasovskii and Carathéodory solution sets coincide | `orthogonal`: a cross/Y-junction is not Clarke regular at its branching point |
| Hauswirth et al., Thm. 6.13 | Prox-regular set; locally Lipschitz field and metric | A unique local Carathéodory solution, also the unique Krasovskii solution | `prior_stronger` whenever SBVC's putative link condition implies prox-regularity |
| Le (2017), Thm. 3.1 | Hilbert space; closed uniformly `r`-prox-regular set; `k`-Lipschitz perturbation | The normal-cone inclusion has a unique locally absolutely continuous global solution | `prior_stronger` on the uniformly prox-regular class; no branching singularity survives the hypotheses |
| Barnard & Wolenski (2013), Prop. 5.1 and Thms. 5.4/6.1 | Finite (C^2) stratification; closures of strata uniformly proximally smooth and relatively wedged; compact convex tangent-valued stratum dynamics with closed graph, linear growth, and the paper's cross-stratum compatibility/Lipschitz conditions | The essential-velocity multifunction identifies realizable velocities and characterizes strong/weak invariance | `prior_weaker` for selection: it establishes which velocities/trajectories are viable, not a unique approximation-independent semiflow |
| Ingalls, Sontag & Wang (2002), Lemma 2.4 (finite-time Filippov--Ważewski form) | Separable Banach space; measurable multifunction; local Hausdorff-Lipschitz dependence; integrable boundedness in a tube; nonempty compact values | A trajectory of the closed-convexified inclusion is uniformly approximable on a compact interval by trajectories of the original inclusion with nearby initial data | `orthogonal`: density/relaxation does not make switching phase irrelevant and does not commute convexification with nonconvex tangent projection |
| Zheng & Wei (2013), normal-cone convergence results | Mosco-convergent general closed sets; sharper conclusions additionally assume **uniform subsmoothness** | Convergence properties of associated normal-cone graphs | `prior_weaker`: it controls variational objects, not unique trajectories or equality of three selectors; it also exposes the uniform geometry absent from bare Mosco convergence |

Verified source entrypoints:

- [Cojocaru & Jonker, *Existence of solutions to projected differential equations in Hilbert spaces*](https://doi.org/10.1090/S0002-9939-03-07015-1)
- [Hauswirth, Bolognani & Dörfler, *Projected Dynamical Systems on Irregular, Non-Euclidean Domains*](https://doi.org/10.1137/18M1229225)
- [Le, *On Properties of Differential Inclusions with Prox-regular Sets*](https://arxiv.org/abs/1606.05197)
- [Barnard & Wolenski, *Flow Invariance on Stratified Domains*](https://doi.org/10.1007/s11228-013-0230-y)
- [Ingalls, Sontag & Wang, *A Relaxation Theorem for Differential Inclusions with Applications to Stability Properties*](https://arxiv.org/abs/math/0206251)
- [Zheng & Wei, *Convergence of the Associated Sequence of Normal Cones of a Mosco Convergent Sequence of Sets*](https://doi.org/10.1137/110851158)

All seven entries resolve to a primary manuscript or publisher DOI record.
No retraction or bibliographic identity conflict was observed in this pass.
The claims are theorem-description claims in analysis/control, so the primary
theorem text is the field-appropriate highest evidence; clinical evidence
hierarchies do not apply.

## Approximation procedures are not yet one theorem family

The phrase “vanishing viscosity” is ambiguous here.  At least three inequivalent
operators occur in nearby literature: additive Brownian noise, normal-penalty
or Moreau--Yosida regularization, and a PDE viscosity term for an associated
Hamilton--Jacobi equation.  Bafico & Baldi's zero-noise Peano result studies the
first, not projection onto a changing nonconvex constraint.  Its limit may be a
probability law on extremal deterministic solutions rather than a deterministic
canonical trajectory.

Gwinner (2007) proves a Mosco-based upper stability result for differential
variational inequalities with convex constraints and weakly converging data.
The indexed full text confirms the convex Hilbert-space framework, but the exact
numbered hypothesis block was not recoverable from the publisher endpoint in
this pass.  It remains `unresolved_match` and is not used to support a theorem.

- [Bafico & Baldi, *Small random perturbations of Peano phenomena*](https://doi.org/10.1080/17442508208833208)
- [Gwinner, *On differential variational inequalities and projected dynamical systems*](https://doi.org/10.3934/proc.2007.2007.467)

No verified source found in this pass proves equivalence of additive
zero-noise, arbitrary smooth-set approximation, and phase-insensitive fast
switching on a genuinely non-prox-regular Whitney-stratified set.

## M0 operator-identity verification

The second primary-source pass sharpened the mismatch between the three
operators rather than identifying an existing equivalence theorem.

| Family | Primary result checked | What is selected | Consequence for SBVC |
|---|---|---|---|
| Peano zero noise | [Bafico & Baldi (1982)](https://doi.org/10.1080/17442508208833208); [Delarue & Flandoli (2014)](https://doi.org/10.3934/dcds.2014.34.4071) | Weak limits of SDE laws near a non-Lipschitz ODE; the limiting object can be a weighted law on extremal solutions | It is not a deterministic branch selector without an additional collapse/conditioning operation |
| Network vanishing viscosity | [Camilli, Marchi & Schieborn](https://arxiv.org/abs/1207.6535) | Solutions of edgewise elliptic Hamilton--Jacobi equations coupled by Kirchhoff conditions, converging to a unique network viscosity solution | The vertex condition is part of the operator; this theorem is not an additive-noise trajectory theorem |
| Junction entropy/flux limiter | [Imbert & Monneau (2017)](https://doi.org/10.24033/asens.2323) | A comparison-principle solution parameterized by a flux limiter for quasi-convex Hamiltonians | Junction uniqueness is conditional on explicit vertex data, not intrinsic to the bare star germ |
| Fast relaxation | [Ingalls, Sontag & Wang](https://arxiv.org/abs/math/0206251) | Density of original-inclusion trajectories in relaxed trajectories under Hausdorff-Lipschitz and boundedness hypotheses | Density does not identify chronological phases or produce a canonical branch |
| Mosco/normal cones | [Zheng & Wei (2012)](https://doi.org/10.1137/110851158) | Convergence of normal cones for Mosco-convergent closed sets, with sharper results under uniform subsmoothness | Bare Mosco convergence is insufficient for trajectory-selection equivalence |
| Projected/sweeping dynamics | [Hauswirth, Bolognani & Dörfler (2021)](https://doi.org/10.1137/18M1229225); [Le (2017)](https://arxiv.org/abs/1606.05197) | Existence on irregular domains and uniqueness under Clarke/prox-regular hypotheses | Crosses and Y-junctions lie outside the uniqueness regime used by the closest theorems |

The network HJ literature therefore supplies a warning, not the desired bridge:
Kirchhoff or flux-limiter data are genuine operator inputs.  Omitting them and
asking three unrelated approximations to discover one selector is not an
operator-independent theorem statement.

## M1 analytic-sequence decision

`SBVC.lean` now contains independently parameterized sequences rather than
finite selector aliases:

1. a symmetric two-atom **vanishing initial-noise** regularization of the
   explicit Peano trajectories `±(t+ε)²`, whose support converges to the two
   distinct extremal solutions;
2. radial sequences on every finite star converge to the common junction while
   retaining their full ray germ;
3. the smooth level sets `xy=±ε²`, whose base points converge to the cross while
   tangent projections of `(1,1)` converge to different vectors;
4. cross and Y chronological switching schedules with equal atomic laws and
   mesh tending to zero, whose first-phase endpoints remain different;
5. upper/lower cusp sequences with the same first-order blow-up limit but
   distinct full germs.

The first item is intentionally not advertised as the Brownian SDE of Bafico--
Baldi; it is an exact vanishing random initial perturbation that can be fully
verified in the current Lean environment.  The literature is used to establish
that a law-valued Peano limit is the correct semantic warning, not to claim the
formal model proves the stochastic theorem.

These examples end the maximal M1 statement: there is no necessary-and-
sufficient agreement region until a common output space and explicit vertex
condition are fixed.  Noise returns a law, smooth-domain projection returns a
field/trajectory, and switching retains chronology.  Any scalar "branch score"
applied after those procedures is an extra comparison operator and must be
declared independently.

## Exact obstruction exposed by the finite atlas

The formal examples in `SBVC.lean` separate four failures:

1. On the cross and a union of two positive cones, one barycentric velocity has
   two metric projections.
2. Two branchwise viable atoms can have a nonviable arithmetic mean.  Thus
   projection and barycentric mixing do not commute.
3. The smooth level-set germs `xy=ε²` at `(ε,ε)` and `xy=-ε²` at
   `(ε,-ε)` both approach the cross, while their tangent projections of `(1,1)`
   are respectively zero and `(1,1)`.
4. Switching schedules with identical empirical atomic law but different first
   phase can select different absorbing branches.
5. Two cusp-like germs have the same singular point and first-order blow-up but
   separate immediately.  A tangent link alone cannot encode germ continuation.

Consequently, Whitney regularity plus a condition stated only on the tangent
cone or first-order blow-up cannot imply the maximal SBVC statement.  This does
not rule out a condition on the full stratified germ or topological link.

## Decision

The maximal SBVC is **not a determinate proposition as currently phrased**.
Its phase-insensitive reading is refuted: the three procedures are not
intrinsically defined and the proposed observables (barycenter plus Wasserstein
variation) discard phase information that can change the selected branch.  A
version whose “link condition” refers to the full germ and explicitly controls
phase remains open rather than refuted.

A restricted finite candidate survives: on a finite local branch atlas, assume a
strict projection-score margin, persistence of the winning branch germ, and a
projection--mixing commutator equal to zero.  If each independently defined
approximation is proved consistent with that same local score, the selectors
agree.  `SBVC.lean` proves the finite strict-margin uniqueness and perturbation
stability core; it does not prove consistency of any analytic approximation.

The maximal analytic classification does **not** survive M1 without fixing a
vertex operator.  The potentially new gap is therefore not “a link condition”
alone.  It is an operator-specific classification of singular germs for which:
classification of singular germs for which:

- the winning branch has a uniform strict margin;
- projection commutes with relaxation of the velocity measure;
- first-order branch choice extends to a unique viable germ; and
- specified approximation families are branch-consistent under set/field
  convergence.

## N0 finite-memory prior identity

The finite N0 construction is intentionally classified as **subsumed**, not
novel.  Three established theories cover its abstract mathematical content:

| Primary source | Exact notion checked | Relation to N0 |
|---|---|---|
| Kemeny & Snell, *Finite Markov Chains*, Theorem 6.3.2 | A partition is strongly lumpable exactly when states in each source block have equal one-step probability into every target block; the quotient is then Markov for every initial law | N0 uses a stronger observable (all controlled finite branch traces), but its quotient/minimality mechanism is the same behavioural state aggregation principle |
| Larsen & Skou (1991), *Bisimulation through Probabilistic Testing* | Probabilistic bisimulation identifies states that no probabilistic test can distinguish and supports behavioural quotienting | N0's equality of all branch-labelled continuation laws is a trace/testing equivalence; in the deterministic absorbing cross/Y examples it also separates exactly the bisimulation classes |
| Tzeng (1992), *A Polynomial-Time Algorithm for the Equivalence of Probabilistic Automata* | Two probabilistic automata are equivalent when every finite input string has the same acceptance probability; equivalence is decidable in polynomial time | Quantifying over every finite admissible continuation and comparing output probabilities is a direct multi-output trace-equivalence specialization |

Verified primary entrypoints:

- [Kemeny & Snell, Chapter 6.3, Theorem 6.3.2](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf)
- [Larsen & Skou, *Information and Computation* 94(1), 1--28](https://doi.org/10.1016/0890-5401(91)90030-6)
- [Tzeng, *SIAM Journal on Computing* 21(2), 216--227](https://doi.org/10.1137/0221017)

The exact Lean statement is not merely one-step lumpability: it fixes an input
alphabet, an explicit history-dependent vertex kernel, and laws on complete
branch-labelled trajectories.  Conversely, it proves only the elementary
coarsest sufficient partition property; it does not formalize a partition
refinement algorithm, a coalgebraic final semantics, or an analytic singular
limit.  Therefore the finite theorem is retained as a project-facing semantic
contract while the pure-mathematics route is parked.

The potentially non-subsumed question is no longer finite minimisation.  It is
whether a named singular fast-switching approximation canonically generates a
finite predictive state, with a topology and convergence theorem strong enough
to make that state intrinsic to the singular germ and vertex operator.  N0
does not establish this and provides no license to proceed to N1 by assumption.

## N1 approximate-prediction prior identity

The finite-horizon N1 theorem is also classified as **subsumed as an abstract
theorem family**.  Its role here is exact formal calibration and transfer to a
specific singular-routing system.

| Primary source | Result checked | Relation to N1 |
|---|---|---|
| Desharnais, Gupta, Jagadeesan & Panangaden (2004), *Metrics for Labelled Markov Processes* | Constructs behavioural metrics for labelled Markov processes, with distance zero tied to bisimulation and quantitative robustness/compositionality | Establishes the broader behavioural-pseudometric setting; N1's finite PMF TV maximum is a simpler trace metric |
| Bian & Abate (2017), *On the Relationship between Bisimulation and Trace Equivalence in an Approximate Probabilistic Context* | Defines approximate probabilistic trace equivalence and proves tight finite-horizon trace bounds in total variation from approximate bisimulation | Directly covers the key finite-horizon/TV semantics that N1 specializes |
| Shalizi & Crutchfield (2001), *Computational Mechanics: Pattern and Prediction, Structure and Simplicity* | Defines causal states by equality of conditional future laws and proves their exact predictive minimality/uniqueness | Subsumes the exact `ε=0` history quotient as predictive sufficient-state theory |
| Marzen & Crutchfield (2016), *Predictive Rate-Distortion for Infinite-Order Markov Processes* | Studies lossy compression of pasts subject to predictive distortion, recast through forward/reverse causal states; also exposes failure of naive finite-length clustering for long memory | Subsumes the general accuracy--memory tradeoff motivation and warns that fixed-H clustering is not an infinite-horizon theorem |

Verified primary entrypoints:

- [Desharnais et al., *Theoretical Computer Science* 318, 323--354](https://doi.org/10.1016/S0304-3975(03)00604-2)
- [Bian & Abate, extended primary manuscript](https://arxiv.org/abs/1701.04547)
- [Shalizi & Crutchfield, *Journal of Statistical Physics* 104, 817--879](https://arxiv.org/abs/cond-mat/9907176)
- [Marzen & Crutchfield, *Journal of Statistical Physics* 163, 1312--1338](https://doi.org/10.1007/s10955-016-1520-1)

Accordingly, neither the packing injection nor the diameter-cover construction
is promoted as new.  The Lean development contributes a precise contract:
actual normalized PMFs, an explicit finite horizon and common trace codomain,
a sharp delayed-phase counterexample, and an exactly computed non-Dirac merge
threshold.  These facts are suitable for falsifying a Flow-oE memory design.

The novelty gate for any later N2 is stricter: one must first fix a real
vanishing-noise singular junction family and prove sharp asymptotics for its
predictive covering number as noise vanishes and horizon grows.  The exponent
must be intrinsic under a declared coordinate class.  Merely running a
clustering algorithm or fitting a rate-distortion curve does not pass this gate.

## Limitations and verification status

This is a targeted theorem-family search rather than a systematic review.
Books by Aubin--Cellina, Aubin--Frankowska, and Attouch were identified through
the primary papers but not inspected theorem-by-theorem.  Novelty remains
blocked until citation-forward/backward searches cover later work on sweeping
process regularization, graph/network junction entropy conditions, and Mosco
limits of nonconvex prox-regular sets.

AI-assisted search and source extraction were used.  Every positive theorem
claim above was checked against a primary paper or publisher record; the one
source lacking recoverable numbered hypotheses is explicitly left unresolved.
