# Counterexample Atlas

The atlas separates four questions that the original SBM statement conflated:
existence of a Kantorovich plan, existence of an optimal Monge map, uniqueness of
the optimizer, and branching of the dynamical geodesics.

## Summary matrix

| Model | Source hypothesis in old SBM | Plan exists | Optimal map | Unique plan | Failure mechanism |
|---|---:|---:|---:|---:|---|
| One atom at a Y junction, two target leaves | yes: δ at a 0D stratum is ≪ℝ⁰ | yes | no | yes | an atom must split |
| Atom at a cone apex | yes | yes | no | yes | apex mass must split; curvature is irrelevant |
| Atom at an orbifold fixed point | yes | yes | no | yes | quotient singular atom must split |
| Atomless Y-stem to two identical branches | yes: ℝ¹-AC on each active edge | yes | generally no at the optimal cost | yes in the symmetric radial model | common-stem branching creates a two-valued conditional |
| Strictly convex hypersurface pair | yes | yes | no in sharp examples | yes | Gangbo–McCann twin graphs |
| 2D square to 1D segment | yes | yes | yes | yes in the stated model | dimension drop alone is harmless |
| Two transverse/intersecting outgoing strata | yes | yes | no in the symmetric radial model | yes | equal-cost exits require conditional splitting |
| Symmetric one-atom/two-exit incidence | yes | yes | no | yes | weighted support is canonical but any labelled first branch is exchanged by an automorphism |

## A. Atomic obstruction shared by Y, cone and orbifold models

Let the source be μ=δₒ at a singular point (o), and let
ν=(δₐ+δ_b)/2 with (a\ne b). The only coupling is
π=δₒ⊗ν, so a Kantorovich optimizer exists for every finite cost. If it were
induced by a map (T), then (T_\#\delta_o=\delta_{T(o)}), which cannot equal
ν. This argument applies without change to:

- the trivalent vertex of a Y-tree;
- the apex of a metric cone with two target rays;
- an orbifold fixed point with two distinct quotient destinations;
- the intersection point of two strata.

It also shows why the old phrase “source conditionals are AC on their active
strata” is insufficient: δₒ≪ℝ⁰ on the zero-dimensional stratum.

## B. Y-tree: unique pair geodesics do not prevent transport branching

Take three unit intervals glued at a vertex (o). Put normalized length on the
incoming stem and put half of normalized length on each outgoing branch, with
the same radial coordinate (t\in[0,1]). If a source point has radial coordinate
(s), the squared distance to either point at radius (t) is

\[
  c(s,(\ell,t))=(s+t)^2,\qquad \ell\in\{L,R\}.
\]

The optimal radial coupling is the one-dimensional antimonotone coupling
(t=1-s). Both target branches require the full uniform radial marginal, so the
conditional at almost every (s) must put weight (1/2) on both labels. A
deterministic choice of one label at each (s) cannot give both branches the
full radial marginal while keeping (t=1-s). Thus the optimal plan is not a
map. The tree has a unique geodesic between every pair of points, but the two
geodesics from (s) to ((L,t)) and ((R,t)) share the segment from (s) to
(o) and then branch. This is exactly the distinction captured by essential
nonbranching / positive-angle hypotheses.

## C. Cone apex and orbifold fixed point

For natural top-dimensional volume, an isolated cone apex or finite-group fixed
point is null. Under the angle and Ricci hypotheses of the stratified-RCD
theorem, existing RCD optimal-map results therefore apply to AC sources. These
spaces are not counterexamples in that measure class.

They become counterexamples only when the SBM measure is allowed to charge the
singular stratum. The atomic construction in A then applies. Hence “singular
geometry” and “singular source measure” must not be merged into one condition.

## D. Dimension collapse: a positive control

Let μ be normalized area on ([-1,1]^2), and let ν be normalized length on
({0}\times[-1,1]). For every admissible plan,

\[
  \mathbb E[(X-Y_1)^2+(Z-Y_2)^2]\geq \mathbb E[X^2],
\]

and equality is achieved by (T(x,z)=(0,z)). Thus a 2D-to-1D target does not
invalidate Brenier theory when the source is AC in the ambient dimension.
The target in Brenier–McCann may be singular.

The asymmetric reverse direction is the dangerous one: a source living only on
a lower-dimensional stratum is not AC with respect to ambient volume, so twist
or an alternative stratumwise theorem is required.

## E. Hypersurfaces and finite multigraphs

Gangbo–McCann prove that quadratic transport between suitable strictly convex
domain boundaries has a unique optimizer supported on at most two continuous
graphs. Their reflected-triangle perturbations show sharply that the full mass
need not lie on either single graph. Ahmadpoor–Moameni extend the multigraph
description to a source layer and finitely many target layers for differentiable
strictly convex costs.

This is not merely nonuniqueness: **the plan may be unique while Monge existence
fails**. It directly motivates replacing SBM's transition-cell maps by weighted
transition graphs or a Markov kernel.

## F. Intersecting strata

Glue one incoming interval to two outgoing intervals at an intersection. With
identical radial target laws, this reduces to B. If the strata cross in an
ambient Euclidean space and the cost is ambient squared distance, orthogonal
supports can be even more degenerate: the cost separates into a source-only and
a target-only term, so every coupling is optimal. Ahmadpoor–Moameni Example 3.4
records precisely this phenomenon.

## Classification result

The atlas rules out all of the following as sufficient conditions:

- pairwise uniqueness of geodesics;
- Whitney regularity alone;
- strict convexity of the scalar distance cost alone;
- source AC separately on active strata when zero-dimensional strata may carry
  mass;
- codimension-one cut-locus pictures without a measure hypothesis.

A valid single-map theorem needs both a source diffuseness condition and a
transport-ray separation condition. For genuinely mixed-dimensional positive
mass, a finite multigraph/kernel theorem is the credible target.

## G. Canonical weights do not imply canonical labels

The balanced atomic plan assigns equal positive weight to two exits and is
invariant under swapping them. The swap has no fixed exit. Consequently, the
plan intrinsically determines the unordered weighted support but cannot select
an equivariant “first” graph. This is not nonuniqueness of the optimal plan—the
plan is unique—but nonexistence of a canonical labelled enumeration under its
own incidence automorphism. Any theorem claiming canonical graphs must either
work modulo permutation or supply extra ordering/orientation data.

## H. Zero-gap wall crossing for a cost-selected plan

Take source masses `(2,1)` and target masses `(1,2)`. The integral `2 × 2`
transport polytope contains exactly two plans:

- a deterministic plan sending the heavy source entirely right and the light
  source left, with minimal branch number one;
- a plan splitting the heavy source across both targets, with minimal branch
  number two.

Give every edge base cost one and add `τ` only to the heavy-left edge. The total
split cost minus the total Monge cost is exactly `τ`. Hence `τ>0` uniquely
selects the Monge plan, while `τ<0` uniquely selects the split plan. For every
`ε>0`, the parameters `ε/4` and `-ε/4` have entrywise cost distance `ε/2<ε`
but select different branch numbers.

This counterexample is not caused by a manually altered support relation: both
plans are feasible in the same transport polytope and cost performs the
selection. It proves that a positive objective/reduced-cost margin is necessary
for local constancy of branch number. It does not establish a novel continuous
stratified invariant because wall crossing of optimal LP bases is classical.

## I. Soft continuity does not rescue the hard selector

For every positive temperature, the Gibbs weights are smooth in the gap. At the
zero wall they equal `(1/2,1/2)`, and in the layer `τ=λε` they remain the exact
nontrivial logistic pair. Nevertheless the hard Monge indicator equals one on
the nonnegative side and zero on the negative side. Points `δ/4` and `-δ/4`
can be arbitrarily close while their hard indicators remain distance one apart.
Lean therefore proves that the hard indicator is not uniformly continuous.

This separates the legitimate soft uncertainty law from an invalid claim that
entropic smoothing makes the zero-temperature branch number continuous.
