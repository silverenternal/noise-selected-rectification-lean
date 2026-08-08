# Proof Dependency Graph

```text
Finite mass profiles
  ├── finite transport plans and marginal equations
  │     ├── one-atom/two-target split plan
  │     │     ├── unique feasible plan → optimal for every finite cost
  │     │     └── no deterministic map
  │     │           ├── Y-junction obstruction
  │     │           ├── cone-apex obstruction
  │     │           ├── orbifold-fixed-point obstruction
  │     │           └── intersecting-strata obstruction
  │     └── map-induced plan constructor
  │           ├── balanced-assignment existence theorem
  │           └── finite 2D→1D optimal projection positive control
  └── admissible-link relation
        ├── incidence rank
        │     └── sharp minimal-branch upper bound
        └── positive source fibres
              ├── canonical conditional edge weights
              └── branch number ≤ 1 iff Monge

balanced two-exit symmetry
  ├── branch number = incidence rank = 2
  └── fixed-point-free exit swap
        └── no intrinsic labelled first branch

integral 2 × 2 transport polytope with positive marginals
  ├── exact two-plan classification
  │     ├── Monge vertex: branch number 1
  │     └── split vertex: branch number 2
  ├── integral positive edges have support gap 1
  └── one-entry parametric cost
        ├── exact objective gap τ
        ├── |cost perturbation| < |τ| → same cost-selected vertex
        └── τ = 0 wall
              └── arbitrarily small perturbations switch branch number

exact relative branch costs (0, τ)
  └── positive-temperature normalized Gibbs law
        ├── positivity + total mass one
        ├── branch relabelling
        │     └── invariant unlabeled expectations
        ├── fixed nonzero gap
        │     ├── exact exponential suboptimal/optimal ratio
        │     └── suboptimal mass → 0 as ε → 0+
        ├── zero gap → balanced law
        └── τ = λ ε boundary layer
              ├── exact logistic law
              └── hard selector is not uniformly continuous
```

The continuous dependency graph is deliberately not collapsed into the finite
one:

```text
global/source-fibre diffuseness
  + link-level metric twist or essential nonbranching
  + incidence noncollapse / regular disintegration
        └── a.e. single-valued c-subdifferential
              └── Monge existence and uniqueness

failure of a.e. single-valuedness
  + finite link valence
  + measurable conditional weights
        └── finite multigraph / kernel decomposition
```

Only the first finite graph is formalized in Lean. The second is a research
dependency map supported by the prior-art comparison, not a theorem in this
route.

The new finite-stability branch is also formalized in Lean. Its terminal node
is standard finite LP sensitivity, so it does not unlock the continuous graph.
The entropic branch is formalized as well and terminates at established
entropic-LP convergence; it also does not unlock the continuous graph.
