# Polar-Flow Prior-Identity Gate

Status: blocking comparison.  Discovering an exact prior identity is a useful
negative result and retires the corresponding novelty claim.

| Theory | Established object | Required comparison with OU rectification | Current decision |
|---|---|---|---|
| Brenier polar factorization | Unique convex-gradient factor minimizing quadratic transport cost in a fixed pushforward fibre | Supplies the equilibrium, not a dynamic construction | `classical_anchor` |
| Angenent--Haker--Tannenbaum minimizing flow | Constrained gradient flow for the Monge problem, with weak and existence analysis | Compare tangent projection, pressure equation, metric, and planar rate | `major_identity_threat` |
| Modin vertical gradient flow | Riemannian gradient of squared distance to identity projected to the fixed-density fibre; connects matrix and diffeomorphism polar decomposition | Determine whether the OU generator is this flow under a state-dependent metric | `major_identity_threat` |
| Fibered-Wasserstein entropic relaxation of AHT | Entropic OT gradient flow in coupling space with weak solutions, stability, and long-time convergence | Compare state space, diffusion term, zero-entropy limit, and selection mode | `nearby_stronger_convergence_theory` |
| HCD smoothed rectification | The identical OU refresh plus exact rectification; marginal preservation and best-loss estimates | Our update operator is prior; only its generator and selection law can be new | `operator_identical_open_asymptotics` |
| Tikhonov/viscosity approximation | Persistent vanishing regularization selects distinguished zeros for monotone/nonexpansive flows | Show why `V_c` satisfies a new structure or why those hypotheses fail | `schedule_principle_prior` |
| Annealed Sinkhorn / Schrödinger bridge | Entropic/noise selection and zero-temperature OT limits | Compare objective, order of limits, full-sequence topology, and sharp schedule | `different_operator_unresolved_limit_relation` |
| Double-bracket and matrix polar flows | Isospectral/orthogonal descent to canonical matrix factors | Compare the complete Gaussian block generator, not only equilibria | `finite_dimensional_identity_threat` |

## First resolved distinction

For a planar rotation `R_theta`, ambient constrained cost descent has angular
speed proportional to `-sin(theta)`.  Exact OU rectification has speed

```text
-kappa(theta) = -(theta-sin(theta)cos(theta))/(2 sin(theta)^2).
```

The quotient is not constant, so the two vector fields are not related by a
global constant time change. More strongly, the positive state-dependent
weight

```text
g_OU(theta) = 2 sin(theta) / kappa(theta)
```

satisfies `g_OU(theta) kappa(theta)=dJ/dtheta`; this is formally proved in
`GaussianViscosityGenerator.lean`. Hence the planar OU flow is exactly a
state-dependent gradient flow of transport cost. This calculation cannot
establish novelty and makes the high-dimensional operator comparison fatal.

## Blocking questions

1. Does the full OU generator equal the vertical gradient of transport cost
   for a metric canonically induced by conditional covariance?
2. Is that metric coercive and complete on a meaningful map class?
3. Does its diffusion/pressure system coincide with a zero-entropy limit of
   the fibered-Wasserstein AHT relaxation?
4. Does the discrete OU-rectification schedule prove a last-iterate result not
   implied by existing minimizing-flow or viscosity-selection theory?
5. Which hypotheses yield strict zero set, and which examples retain
   nonoptimal equilibria?

No claim of a new polar-factor flow is allowed until these questions are
answered at theorem level.
