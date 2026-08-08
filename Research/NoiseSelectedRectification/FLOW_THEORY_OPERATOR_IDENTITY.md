# Flow Theory Operator-Identity Gate

Status: theorem-level prior-identity review, completed 2026-08-04. This is a
bounded comparison of the sources listed below, not an exhaustive novelty
search. A result is marked `unresolved` whenever the checked source does not
settle the operator identity or its theorem label could not be recovered from
the primary text. No novelty conclusion may be inferred from an unresolved
entry.

## Claims being compared

Let

```text
M(gamma_d,nu) = {T : T_# gamma_d = nu},
V_c(T)         = exact rectification after OU refresh of (X,T(X)),
A(T)           = lim_(c downarrow 0) (V_c(T)-T)/c.
```

The identity gate separates three possible claims:

1. **Generator claim:** the one-sided graph limit exists on a named tangent
   domain and has an intrinsic formula, rather than a formally chosen vector
   field.
2. **Polar-selection claim:** the generated evolution stays in the fixed
   pushforward fibre and selects its Brenier representative.
3. **Product claim:** nonstationary products
   `V_(c_(n-1)) ... V_(c_0) T` obey a sharp accumulated-noise criterion,
   including a matching finite-noise-mass obstruction.

The fixed fibre, the Brenier equilibrium, generic constrained cost descent,
and abstract semigroup product formulas are not candidate new objects.

## Theorem-level comparison matrix

| Source and checked result | Object and evolution/generator | Metric and constraint | Topology and conclusion | Relation to the three claims |
|---|---|---|---|---|
| Angenent--Haker--Tannenbaum (AHT), Lemmas 5.1--5.2, Theorem 9.1, Proposition 9.6, Proposition 10.1 | Couplings in `X` with two fixed marginals. Equations (20), (23)--(24) move the source coordinate with `v=-(1/mu_0) P A_s^2 P E(Phi_x|x)`; `A_s=I` is the unregularized case. | Source-measure-preserving diffeomorphism orbit; Helmholtz projection and a selectable smoothing operator `A_s`. This is not the OU refresh/conditional-mean endpoint derivative. | `X` has weak-* topology. The regularized flow is global (Theorem 9.1); cost has an exact dissipation identity (Lemma 5.1); omega-limits are critical (Proposition 9.6). Generalized unregularized omega-limits are closed, connected critical sets (Proposition 10.1). | `prior_stronger` for coupling-level constrained cost descent and critical omega-limits; `unresolved_match` for equality with `A`; no Brenier last-iterate selection or sharp OU schedule theorem. |
| Modin, Theorem 2.1 and Section 2.2.1, equations (15)--(18) | Smooth diffeomorphisms in a fixed-pushforward fibre. The vertical flow is `eta_dot=-Proj_Ver grad^G J`; explicitly `eta_dot+2(eta-id)=-grad p o eta`. | Flat `L^2(mu_0)` metric, restricted to the fibre `eta_#mu_0=mu_1`; pressure solves the weighted divergence constraint. | Smooth-diffeomorphism geometry. Theorem 2.1 identifies the polar/Brenier factor under the paper's smooth hypotheses. Section 2.2.1 proposes the vertical flow and its equilibrium but proves no infinite-dimensional global convergence theorem. | `identical_anchor` for fibre geometry and equilibrium; `major_identity_threat` if the OU generator is this field under a canonical metric. A metric chosen after computing an orbit is not a distinction. |
| Jansson--Modin, Theorems 1--2 | Matrices `B in GL(n)` on `B Sigma_0 B^T=Sigma_1`; equation (7) is the projected vertical gradient of the quadratic Monge cost. | Weighted Frobenius metric `G_B(U,U)=Tr(Sigma_0 U^T U)` restricted to the congruence fibre. | Ordinary finite-dimensional matrix topology. Theorem 1 gives the generalized polar factor; Theorem 2 gives a global solution and convergence to it for initial matrices in the identity component of `GL(n)`. | `prior_stronger` for continuous Gaussian-matrix polar selection. The endpoint and the fact of Gaussian polar convergence are not independent. The exact OU discrete map, its infinitesimal field, and a sharp variable-step threshold remain different questions. |
| Ambrosio--Figalli, Theorem 1.2, Theorem 4.10, Proposition 4.11 | A given Sobolev vector field `b:(0,T) x E -> H` on an abstract Wiener space and its Gaussian regular Lagrangian flow. | No polar-fibre transport metric. Hypotheses control `b` in Gaussian `L^p`, its symmetric derivative and Gaussian divergence in `L^q`, and exponential integrability of the negative divergence. | Almost-everywhere `L^r`-regular flow. Theorem 1.2 gives existence/uniqueness and density bounds; Theorem 4.10 gives `L^1(gamma)` convergence uniformly in time under approximation; Proposition 4.11 gives the flow/evolution-family composition law. | `prior_stronger_infrastructure` for realizing and stabilizing a *known* field. It neither constructs `A` nor proves that the OU difference quotient has these bounds, preserves the fibre, or selects Brenier. |
| Crandall--Liggett, Theorem I | An accretive/m-accretive, possibly multivalued operator on a Banach space; the semigroup is built from resolvents `(I+tA/n)^(-n)`. | Banach norm and resolvent contraction/range hypotheses, not a transport metric. | Strong norm convergence, locally uniform in time, to a nonlinear contraction semigroup, with the differential inclusion interpreted on the operator domain. | `prior_stronger` once `-A` (with the appropriate sign) is proved m-accretive and `V_c` is proved to be its resolvent. Neither fact is currently known; tangency of `V_c` alone is insufficient. |
| Brézis, *Opérateurs maximaux monotones...*, Chapter III, Theorem 3.1 (`exact edition-level label unresolved`) | Maximal monotone evolution in a Hilbert space, with contraction semigroup and strong solution theory for `u'+Au` (and forced variants). | Hilbert inner product and maximal monotonicity. | Strong Hilbert topology and nonexpansive semigroup. | `prior_stronger` conditional infrastructure. The present map fibre is not yet a proved Hilbert convex domain, and the OU generator is not yet proved maximal monotone. |
| Chernoff, *Note on Product Formulas for Operator Semigroups*, main theorem (`theorem label unresolved`) | A linear bounded-operator family `F(t)` tangent at zero to the generator of a `C_0` semigroup; products `[F(t/n)]^n`. | Banach norm, stability/contraction bounds, strong continuity, and generator-core tangency. | Strong operator convergence, locally uniform in the macroscopic time in the standard formulation. | `prior_stronger` for equal-step linear product approximation after its hypotheses are verified. It does not by itself cover nonlinear `V_c`, state-dependent map fibres, unequal `c_k`, or infinite accumulated time and polar selection. |

Here `A_s` denotes AHT's smoothing operator and must not be confused with the
candidate rectification generator `A`.

## 1. AHT is a genuine operator-level collision, but not an identity yet

AHT's state space is larger than the graph-map fibre: it is the compact
weak-* space of nonnegative measures on `Omega_0 x Omega_1` with prescribed
marginals. Its source-rearrangement action includes graph measures but also
admits non-graph limits. For a cost `Phi`, equation (18) forms the conditional
force `W=E(Phi_x|x)`, and equation (20) applies a Helmholtz/smoothing mobility
to its divergence-free part. Equations (23)--(24) then give the coupling
continuity equation.

This comparison blocks a broad claim that Flow Theory first introduces
transport-cost descent on a fixed-marginal orbit. Lemma 5.1 already gives the
energy identity, Lemma 5.2 the equality case, Theorem 9.1 global existence for
the regularized flow, and Propositions 9.6 and 10.1 critical omega-limit
statements. It does **not** establish the desired selector: AHT explicitly has
the product coupling `mu_0 x mu_1` as a stationary point, and its long-time
theorems conclude criticality rather than convergence to the Monge map.

The surviving identity question is exact, not verbal:

```text
Does D_(c=0+) V_c(T) equal the AHT pressure-projected force,
possibly through one canonical conditional-covariance mobility?
```

The already proved planar mismatch rules out only a constant global time
rescaling. The positive state-dependent planar metric shows that such a
mismatch does not rule out a variable-metric identity. The high-dimensional
principal symbol, pressure equation, null space, and domain must be compared.

**Verdict:** generator identity `unresolved`; generic descent claim prior;
global Brenier selection not supplied by the checked AHT theorems.

## 2. Modin and Jansson--Modin fix the polar baseline

Modin's metric is

```text
G_eta(U,U) = integral |U(x)|^2 d mu_0(x),
```

and the vertical tangent vectors are exactly those whose Eulerian velocity is
weighted-divergence-free for the pushed density. Section 2.2.1 projects the
gradient of squared distance to the identity onto this vertical space. Thus
the fixed-fibre geometry, pressure projection, quadratic cost, and polar
equilibrium are established prior structure. The paper itself distinguishes
this field from AHT in Remark 2; it does not prove global convergence of the
infinite-dimensional vertical flow.

Jansson--Modin closes the finite-dimensional Gaussian version. Theorem 2 is
strictly stronger than any claim merely saying that a continuous vertical
matrix flow reaches the Gaussian Monge/polar factor. Therefore:

- the Gaussian polar endpoint is prior;
- continuous Gaussian vertical-flow convergence is prior;
- a state-dependent metric representation of the planar OU field is not, by
  itself, an independent polar-flow theorem;
- the full OU field may remain distinct only if its canonically derived
  mobility, skew/null components, or product consequences differ.

The project must compute the full matrix OU vector field and compare it to
Jansson--Modin equation (8), not compare only equilibria or angular signs.

**Verdict:** polar target and Gaussian continuous selector `prior_stronger`;
OU generator identity in dimension greater than two `unresolved`.

## 3. Regular Lagrangian flows do not create the generator

Ambrosio--Figalli Theorem 1.2 is the correct route for an almost-everywhere
Gaussian flow once the candidate vector field has been derived. It requires,
among other hypotheses, Gaussian `L^p` control of the field, `L^q` control of
its symmetric derivative and Gaussian divergence, and exponential control of
the negative divergence. Theorem 4.10 makes the realization stable under
approximations, while Proposition 4.11 supplies the composition law.

None of those results proves the singular endpoint differentiation

```text
(V_c(T)-T)/c -> A(T),
```

nor the representative independence of rectification, the fixed-pushforward
tangent constraint, or the strict zero set. In particular, invoking a regular
flow theorem before verifying its hypotheses for the conditional-covariance
field would assume the analytic bridge that Flow Theory needs to prove.

**Verdict:** RLF existence/stability/semigroup is prior conditional
infrastructure; generator derivation and polar selection remain open.

## 4. Nonlinear semigroup theory is conditional, not a shortcut

Crandall--Liggett and Brézis show that once an operator is m-accretive/maximal
monotone in a specified Banach/Hilbert geometry, resolvent products generate a
nonexpansive nonlinear semigroup. That conclusion would retire a claim that
Flow Theory invents semigroup generation from a monotone operator. It cannot
currently be applied because all of the decisive premises are unproved:

1. the graph limit defining `A` exists and is closed or closable;
2. the chosen fibre completion is an appropriate Banach/Hilbert state space;
3. `-A` has the required accretivity sign and maximal range property;
4. `(I-cA)^(-1)` is `V_c`, or `V_c` approximates that resolvent with a
   quantified uniform error;
5. the generated semigroup preserves the regular map/RLF stratum.

Failure of a pure gradient identity also matters: a genuine skew component
may preserve energy without being monotone in the proposed metric. In that
case a hypocoercive evolution theorem, rather than maximal-monotone theory,
would be needed.

**Verdict:** semigroup generation is known under hypotheses; applicability to
the rectification generator is `unresolved`.

## 5. Chernoff does not settle the nonstationary annealing theorem

The classical Chernoff formula concerns a linear family tangent to a known
`C_0`-semigroup generator and the equal-step finite-time product
`[F(t/n)]^n`. The desired recurrence differs in four material ways:

- `V_c` is nonlinear on a constrained map/coupling space;
- steps `c_k` are unequal and may depend on a schedule;
- the selection statement uses accumulated slow time
  `tau_n=sum_(k<n)c_k -> infinity`, rather than fixed `t`;
- the conclusion is convergence to one polar equilibrium and includes a
  converse obstruction when `sum c_k < infinity`.

Chernoff tangency would become useful only after a stable nonlinear analogue
is selected and a uniform local truncation bound is proved on invariant
sublevels. It cannot replace the error accumulation, compactness, strict-zero,
or infinite-time arguments. Crandall--Liggett is closer if `V_c` is a genuine
resolvent; Chernoff is closer if it is merely a consistent stable one-step
map. Neither identity is currently proved.

The finite Gaussian nonsummable/summable dichotomy already formalized in this
project is therefore not subsumed by the checked Chernoff statement. This is
only a bounded non-identity result: variable-step nonlinear product and
Tikhonov literature still requires a separate exhaustive comparison before a
novelty claim.

**Verdict:** equal-step finite-time product principle prior; exact OU
nonstationary product theorem `potentially_independent_but_unresolved`.

## Claim-by-claim decision

| Proposed content | Decision after this gate | Required evidence before promotion |
|---|---|---|
| Fixed-pushforward fibre and Brenier/polar equilibrium | `prior` | Cite Brenier/Modin; do not advertise as Flow Theory novelty. |
| Constrained quadratic-cost descent on that fibre | `prior` | Cite AHT and Modin. |
| Gaussian continuous polar convergence | `prior_stronger` | Cite Jansson--Modin Theorem 2. |
| Exact OU-rectification graph generator | `unresolved`, possibly independent | Prove the one-sided limit with remainder and compare its complete operator, domain, pressure, and mobility to AHT/Modin. |
| Canonical gradient + skew + null decomposition | `unresolved`, possibly independent | Derive the metric from conditional covariance; prove intrinsicness and classify every zero mode. |
| Non-Gaussian global Brenier selection | `unresolved` | Establish well-posedness, compactness, strict zero set, and exclude AHT-type nonoptimal critical measures. |
| Gaussian discrete OU schedule dichotomy | `not identified in checked sources` | Preserve as a bounded special-case result; perform a separate variable-step nonlinear-product search before claiming novelty. |
| General sharp nonstationary product theorem | `unresolved`, possibly independent | Prove stable consistency, infinite-time selection, necessity, and distinguish nonlinear Chernoff/Tikhonov results. |

The strongest defensible present statement is therefore:

> Existing work supplies the fixed-fibre polar geometry, constrained
> transport-cost flows, finite Gaussian vertical-flow convergence, Gaussian
> regular-flow realization tools, and abstract semigroup/product machinery.
> What is not identified by the checked theorems is the exact
> OU-rectification generator and a sharp nonlinear variable-step selection law
> for its actual finite-noise updates.

This is a research boundary, not a title-level novelty claim.

## Primary sources checked

1. S. Angenent, S. Haker, and A. Tannenbaum, [*Minimizing Flows for the
   Monge--Kantorovich Problem*](https://doi.org/10.1137/S0036141002410927),
   SIAM Journal on Mathematical Analysis 35 (2003), 61--97. Results checked:
   Lemmas 5.1--5.2, Theorem 9.1, Proposition 9.6, Proposition 10.1, and
   equations (20), (23)--(24).
2. K. Modin, [*Geometry of Matrix Decompositions Seen Through Optimal
   Transport and Information Geometry*](https://doi.org/10.3934/jgm.2017014),
   Journal of Geometric Mechanics 9 (2017), 335--390. Results checked:
   Theorem 2.1, Section 2.2.1, equations (15)--(19), and the matrix restriction.
3. E. Jansson and K. Modin, [*Convergence of the Vertical Gradient Flow for
   the Gaussian Monge Problem*](https://doi.org/10.3934/jcd.2023008), Journal
   of Computational Dynamics 11 (2024), 410--421. Results checked: Theorems
   1--2 and equations (4), (7)--(10).
4. L. Ambrosio and A. Figalli, [*On Flows Associated to Sobolev Vector Fields
   in Wiener Spaces: An Approach à la DiPerna--Lions*](https://arxiv.org/abs/0803.1359).
   Results checked: Theorem 1.2, Theorem 4.10, Proposition 4.11.
5. M. G. Crandall and T. M. Liggett, [*Generation of Semi-Groups of Nonlinear
   Transformations on General Banach Spaces*](https://doi.org/10.2307/2373376),
   American Journal of Mathematics 93 (1971), 265--298. The main generation
   result checked: Theorem I (the nonlinear resolvent exponential formula).
6. H. Brézis, [*Opérateurs maximaux monotones et semi-groupes de contractions
   dans les espaces de Hilbert*](https://sites.math.rutgers.edu/~brezis/PUBlications/Operateurs%20Maximaux%20Monotones.pdf),
   North-Holland Mathematics Studies 5 (1973). Chapter III was checked; the
   precise theorem numbering is `unresolved` across the available scan and
   edition metadata.
7. P. R. Chernoff, [*Note on Product Formulas for Operator
   Semigroups*](https://doi.org/10.1016/0022-1236(68)90020-7), Journal of
   Functional Analysis 2 (1968), 238--242. The main product statement was
   checked; the original article's theorem label remains `unresolved` in the
   accessible primary metadata/full-text path.
