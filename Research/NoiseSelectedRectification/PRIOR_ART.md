# Noise-Selected Rectification Prior-Art Ledger

This ledger treats discovery of an existing theorem as a useful result, not a
failed search. A prior theorem that subsumes a proposed claim retires the
novelty claim, but it may still be reproduced in Lean and transferred into
FlowA with explicit attribution.

Status: theorem-level first pass, not an exhaustive novelty review. Last
searched: 2026-08-03.

The stricter 2026-08-04 adversarial comparison is in
[`THEOREM_LEVEL_PRIOR_ART_GATE.md`](THEOREM_LEVEL_PRIOR_ART_GATE.md). It uses only
`covered`, `partial`, and `unresolved` verdicts and supersedes this ledger when
assessing the explicit radial-twist, posterior-gate, tail, weak-continuity, and
Koopman-differentiability claims.

## Comparison protocol

For each proposed NSR definition, lemma, counterexample, or theorem, record:

- exact bibliographic identity and publication status;
- theorem/proposition number after reading the full source;
- assumptions, conclusion, topology, cost, and convergence mode;
- proof machinery and reusable intermediate lemmas;
- relationship: `identical`, `prior_stronger`, `prior_weaker`, `special_case`,
  `orthogonal`, `counterexample`, or `unresolved_match`;
- novelty decision and concrete FlowA transfer decision.

Abstract-level similarity is insufficient for declaring a match. An
`unresolved_match` blocks novelty claims until the full theorem is compared.

## Initial theorem landscape

| Work | Verified result boundary | Current relationship to NSR | Reuse decision |
|---|---|---|---|
| Liu, Gong, and Liu, *Flow Straight and Fast* | Ordinary rectification preserves endpoint marginals, does not increase convex transport costs, and recursive rectification increases straightness. | `prior_stronger` for generic convex-cost monotonicity; it does not by itself establish noise-selected Brenier convergence. | Reuse rectification definitions, cost descent identities, and straight fixed-point criteria. |
| Q. Liu, *Rectified Flow: A Marginal Preserving Approach to Optimal Transport* | Cost-specific `c`-rectification is designed to solve a fixed convex optimal-transport problem while preserving marginals. | `unresolved_match` and the closest novelty threat: NSR is non-novel if invariant noise is only an implicit implementation of this operator. | Compare the operators algebraically before NSR-2 is admitted. Reuse marginal-preserving and fixed-point optimality lemmas if distinct. |
| Hertrich, Chambolle, and Delon, *On the Relation between Rectified Flows and Optimal Transport* | Straight or gradient-constrained rectified flows require stronger conditions than previously claimed to imply optimal transport; the paper supplies Gaussian analysis and counterexamples. | `unresolved_match` and counterexample source for parts of NSR-1 until its individual propositions are compared. | Import its obstruction taxonomy into the blueprint and avoid repeating invalid gradient-field equivalences. |
| Chen, Georgiou, and Pavon, *On the Relation between Optimal Transport and Schrödinger Bridges* | Develops stochastic-control and fluid formulations and studies optimal transport with prior as a zero-noise limit of Schrödinger bridges, including Gaussian cases. | `unresolved_match`: any annealed-noise selection claim must be separated from this established zero-noise theory. | Compare objectives, reference processes, marginal constraints, and limiting modes before claiming a new selection principle. |
| Zhang and Scott, *Flow Straight and Fast in Hilbert Space: Functional Rectified Flow* | Extends rectified-flow foundations to separable Hilbert spaces using continuity-equation superposition machinery. | `orthogonal` for the finite-dimensional first phase, but a potential `prior_stronger` result for later infinite-dimensional ambitions. | Do not plan a Hilbert-space extension before comparing its assumptions and superposition results. |
| Boț and Nguyen, *Tikhonov regularization of monotone operator flows not only ensures strong convergence...* | Theorem 2.4 proves strong convergence to the minimum-norm zero for the `1/t` Tikhonov flow; Theorem 2.7 gives strong convergence for persistent vanishing schedules satisfying an integrable-derivative or relative-derivative condition. | `prior_stronger` for Hilbert-space monotone/nonexpansive fixed-point selection. It does **not** cover a nonmonotone rectification operator on coupling space. | VPSP must isolate the missing nonmonotone/measure-valued mechanism; a generic "vanishing perturbations select a fixed point" claim is not novel. |
| Cominetti, Peypouquet, and Sorin, *Strong asymptotic convergence of evolution equations governed by maximal monotone operators with Tikhonov regularization* | For `-ẋu(t) ∈ A(u(t)) + epsilon(t)u(t)`, vanishing nonsummable regularization selects the least-norm zero for subdifferentials; bounded variation gives the general maximal-monotone result, and failure without it has a counterexample. | `prior_stronger` for the schedule-persistence principle and a warning that vanishing+nonsummable alone need not suffice. | The VPSP schedule must include a variation/regularity hypothesis or prove why the Gaussian rectification recurrence makes it unnecessary. |
| Angenent, Haker, and Tannenbaum, *Minimizing Flows for the Monge--Kantorovich Problem* | Defines a constrained minimizing flow for Monge transport and studies weak solutions plus short- and long-time existence. | `major_identity_threat`: generic fixed-pushforward cost descent is prior. | Compare the OU generator's pressure projection and metric with the AHT PDE before claiming a new polar flow. |
| Modin, *Geometry of Matrix Decompositions Seen Through Optimal Transport and Information Geometry* | Section 2.2.1 defines the vertical gradient flow of squared distance to identity on a fixed-pushforward fibre; Sections 2.3--2.4 relate its linear restriction to matrix polar decomposition. | `major_identity_threat`: the proposed strong form may be a preconditioned vertical flow. | Compute the full tangent operator and induced metric; a scalar orbit time change is insufficient. |
| Jansson and Modin, *Convergence of the Vertical Gradient Flow for the Gaussian Monge Problem* | Theorem 2 proves global existence and convergence of the matrix vertical gradient flow to the polar factor for every initial matrix in the identity component of `GL(n)`. | `prior_stronger` for global Gaussian matrix polar selection by the vertical flow. | Any Gaussian-only convergence claim is non-novel; use it as the exact comparison flow. |
| Cancès, Matthes, Medina, and Schmitzer, *Continuum of Coupled Wasserstein Gradient Flows* | Establishes weak solutions, long-time asymptotics, stability, and discrete-to-continuous convergence for an entropic relaxation of AHT in a fibered Wasserstein metric. | `nearby_stronger_convergence_theory`; not yet shown identical to OU rectification. | Compare zero-entropy/noise limits, pressure terms, state space, and topology. |
| Shigekawa, *De Rham--Hodge--Kodaira's Decomposition on an Abstract Wiener Space*, as restated by Yang | The Weitzenbock identity `Delta_q=L+q Id`, exact/coexact Hodge decomposition, and vanishing harmonic forms for `q>=1` are classical on Gaussian/Wiener space. | `prior_stronger` for the weighted-Hodge split and the spectrum `n+1` on degree-`n` one-forms. | Treat Hodge theory as an input. Only an identification of the rectification derivative with `-Delta_1/6` can be independent. |
| Yang, *Ito--Wiener Chaos and the Hodge Decomposition on an Abstract Wiener Space* | Gives a Fock-space/representation-theoretic proof and characterizes exact and coexact chaos sectors. | `prior_stronger` for chaos-level Hodge structure. | Reuse the chaos decomposition and domain language; do not claim the Hermite split as new. |
| Lee and Trutnau, *Weighted Helmholtz--Hodge Decompositions, Lyapunov Functions, and Invariant Measures* | Relates weighted divergence-free drifts to infinitesimal invariance and treats nonlinear polynomial perturbations preserving a potential. | `active_2026_identity_threat` for the radial-twist and invariant-measure layer. | Compare the precise polynomial drift classes and uniqueness statements before promoting a nonlinear Hodge claim. |
| Ambrosio and Figalli, *On flows associated to Sobolev vector fields in Wiener spaces: an approach a la DiPerna--Lions* | Theorem 1.2 gives existence and uniqueness of Gaussian `L^r`-regular flows from finite Gaussian `L^p` velocity, finite `L^q` symmetric derivative and Gaussian divergence, plus exponential integrability of the negative Gaussian divergence. It is global in time when the exponential condition holds for every constant. | `prior_stronger_infrastructure` for an a.e. Gaussian flow generated by a polynomial coexact field; it does not prove the NSR endpoint derivative or polar selection. | Replace the false all-point classical-completeness bridge by an explicitly instantiated regular-flow bridge, if its topology and differentiability obligations close. |
| Ambrosio, Colombo, and Figalli, *Existence and uniqueness of maximal regular flows for non-smooth vector fields* | Theorems 5.7 and 7.6 separate local maximal-flow existence from global no-blow-up criteria and make clear that compression/divergence and growth assumptions play distinct roles. | `counterexample_discipline`: supports the distinction between a.e. regular flow and every-point classical completeness. | State growth/Lyapunov hypotheses for the classical core; do not infer them from weighted divergence. |
| Bansal, Roy, Rinaldo, and Sarkar, *On the Convergence and Straightness of Rectified Flow* (AISTATS 2026) | Bounds sampling error using piecewise straightness and gives sufficient conditions for one rectification to produce a straight or Monge coupling. | `orthogonal_nearby`: it addresses discretization and straightness, not the OU-refresh Frechet generator, Gaussian one-form Hodge operator, or polar-fibre selection. | Reuse its separation of path geometry from sampling error; do not present straightness as the NSR selector. |

## Decisive 2025--2026 comparison

The closest known result is substantially closer than the original VPSP plan
suggested:

- Liu's Example 3.5 already gives the isotropic-Gaussian rotation: a
  nonidentity, nonreflecting rotation coupling is straight but nonoptimal.
- Liu's Theorem 5.6 claims fixed point = zero loss = `c`-optimal under its
  regularity assumptions. Hertrich--Chambolle--Delon Proposition 10 identifies
  a support gap in the proof; their Theorem 11 restores the equivalence after
  requiring full support of every interpolation marginal.
- Hertrich--Chambolle--Delon Example 16 injects Gaussian noise before each
  rectification step. This is not merely analogous to VPSP: for a standard
  Gaussian source it is the same marginal-preserving mixing pattern
  `sqrt(1-c_i) Z_0 + sqrt(c_i) W_i`.
- Their Theorem 18 proves rectifiability and preservation of both marginals at
  every smoothed step, together with
  `min_{i<K} L^(i) = O(1/K + average_{i<K} c_i)`.
- The paragraph immediately after Theorem 18 explicitly leaves convergence of
  smoothed rectification to optimal transport open.
- Their Corollary 17 proves that arbitrarily small flow-matching loss after
  smoothing can coexist with transport energy and endpoint cost close to four.
  Therefore loss cannot serve as the strict selection functional required by
  VPSP-4.

Relationship: `prior_stronger` for well-posedness, marginal preservation, and
loss-rate claims; `open_boundary` for convergence of the smoothed iterates to
optimal transport; `counterexample` to any proof using loss as a strict
Lyapunov functional.

## Novelty decision after the first pass

The broad abstract VPSP wording is frozen and may not be advertised as a new
theorem. Vanishing-viscosity/Tikhonov selection already handles important
monotone and nonexpansive classes. The only surviving high-value question is a
sharp extension of smoothed rectification Theorem 18:

> Under which checkable support, compactness, schedule-persistence, and
> symmetry-breaking hypotheses does the *entire sequence* of smoothed
> rectification iterates converge to the quadratic optimal coupling?

This question is still not a theorem. Before an abstract formulation is
promoted, the Gaussian cross-covariance recurrence must either prove selection
or expose a surviving nonoptimal attractor.

## Matrix Gaussian identity-gate resolution

The focused theorem-level audit is recorded in
`MATRIX_GAUSSIAN_PRIOR_ART.md`. Hertrich--Chambolle--Delon Theorem 3 is
prior-stronger for the one-step Gaussian conditional velocity, and their
Theorem 18 uses the identical smoothing operator. Neither result integrates
the repeated cross-covariance recurrence or proves optimal-transport
selection. Liu Example 3.5 supplies the indispensable unsmoothed rotation
fixed point. No checked primary source was found that combines the orthogonal
spectral reduction, strict principal-angle recurrence, and the sharp
nonsummable/summable schedule dichotomy proved in this route. This is a bounded
identity audit, not a claim that no such paper can exist.

That bounded distinction does not make a general polar-flow claim new. Modin's
vertical flow and Jansson--Modin Theorem 2 already give Gaussian matrix polar
selection for a different continuous vector field. The exact OU planar
generator is not a constant time-rescaling of the ambient vertical flow, but
this distinction is insufficient: `GaussianViscosityGenerator.lean` now
formally constructs a positive state-dependent metric for which the OU angular
field is exactly gradient descent of the same transport cost. The
high-dimensional metric/operator identity remains a fatal prior-identity test.

## Verified source entrypoints

- [Flow Straight and Fast: Learning to Generate and Transfer Data with
  Rectified Flow](https://openreview.net/forum?id=XVjTT1nw5z)
- [Rectified Flow: A Marginal Preserving Approach to Optimal
  Transport](https://arxiv.org/abs/2209.14577)
- [On the Relation between Rectified Flows and Optimal
  Transport](https://openreview.net/pdf/7e8cfd0bbf72d3da5b2138a0f50982c6bca7b946.pdf)
- [On the Relation between Optimal Transport and Schrödinger
  Bridges](https://arxiv.org/abs/1412.4430)
- [Flow Straight and Fast in Hilbert Space: Functional Rectified
  Flow](https://arxiv.org/abs/2509.10384)
- [Tikhonov regularization of monotone operator flows not only ensures strong
  convergence of the trajectories but also speeds up the vanishing of the
  residuals](https://arxiv.org/abs/2406.00852)
- [Strong asymptotic convergence of evolution equations governed by maximal
  monotone operators with Tikhonov regularization](https://doi.org/10.1016/j.jde.2008.08.007)
- [Minimizing Flows for the Monge--Kantorovich Problem](https://doi.org/10.1137/S0036141002410927)
- [Geometry of Matrix Decompositions Seen Through Optimal Transport and Information Geometry](https://arxiv.org/abs/1601.01875)
- [Convergence of the Vertical Gradient Flow for the Gaussian Monge Problem](https://arxiv.org/abs/2305.19788)
- [Continuum of Coupled Wasserstein Gradient Flows](https://arxiv.org/abs/2411.13969)
- [Ito--Wiener Chaos and the Hodge Decomposition on an Abstract Wiener Space](https://arxiv.org/abs/1111.1295)
- [Weighted Helmholtz--Hodge Decompositions, Lyapunov Functions, and Invariant Measures](https://arxiv.org/abs/2605.25715)
- [On flows associated to Sobolev vector fields in Wiener spaces: an approach a la DiPerna--Lions](https://arxiv.org/abs/0803.1359)
- [Existence and uniqueness of maximal regular flows for non-smooth vector fields](https://arxiv.org/abs/1406.3701)
- [On the Convergence and Straightness of Rectified Flow](https://openreview.net/pdf?id=qKKxzTucgy)

The venue metadata of Functional Rectified Flow must be rechecked before
citation in a paper because search indexes currently expose multiple submission
identifiers.

## Pending searches

- invariant-measure Langevin perturbations acting on one marginal of a coupling;
- annealed Markov kernels followed by conditional-mean projection;
- convergence of nonlinear operators on coupling spaces to Brenier maps;
- exact Gaussian cross-covariance recurrence under the mixing operator in
  Hertrich--Chambolle--Delon Theorem 18;
- vanishing-viscosity selection among non-optimal straight couplings;
- recent citations to the 2025 rectified-flow/optimal-transport counterexamples;
- comparison with Cominetti--Peypouquet--Sorin viscosity-selection conditions
  cited in Boț--Nguyen Remark 2.8.
