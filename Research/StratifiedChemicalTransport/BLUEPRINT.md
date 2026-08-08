# Blueprint: Finite Obstructions and a Restricted Stratified Transport Theorem

This blueprint follows the counterexample-first/PFR pattern: isolate the smallest
obstruction, prove it exactly, state the dependency graph, and only then formulate
a restricted positive theorem. It does not claim a continuous Brenier theorem.

## Corrected research statement

The old universal statement is retired. The working dichotomy is:

1. **Single-map regime.** A globally diffuse source plus metric twist or
   essentially nonbranching, nondegenerate reference geometry yields a Monge
   map. This regime is largely existing theory.
2. **Stratified splitting regime.** If an active source point/conditional sees
   several indistinguishable exit strata, the optimizer is a finite weighted
   multigraph or kernel, not a map.

The potential new theorem would have to be an intrinsic graph-count and
canonical-*unlabelled*-weight result for the second regime, not a universal
Brenier map. M0 shows that finite target-layer graph counts alone are prior art.

## Candidate incidence/link condition

For a single-map theorem, the incidence data must satisfy all three independent
gates below on the transport-relevant support:

- **Diffuse-source gate:** no source atom is required to feed two positive target
  masses. In a continuous theorem this should be global μ≪m for one locally
  doubling reference measure, or a proved non-atomic disintegration on every
  transition fibre.
- **Link separation gate:** distinct target exits have separated first-order
  cost signatures on a positive-density cone in the source stratum. This is a
  stratified version of local metric twist, stronger than pairwise unique
  geodesics and violated by common-stem Y branching.
- **Incidence noncollapse gate:** contraction of a positive source set toward an
  incident target does not become null before the endpoint. This mirrors
  qualitative nondegeneracy and is incompatible with simply placing atoms on
  mobile zero-dimensional strata.

These gates are plausible and sufficient only insofar as they reduce locally to
known metric-twist or Kell hypotheses. Their necessity in a broad continuous
Whitney class is **not proved**.

## Formal scope

Lean formalizes a finite mass-unit model, which is adequate for the atomic and
assignment obstructions:

- finite source and target types;
- natural-number masses and transport matrices;
- row/column marginal constraints;
- finite natural-number costs and plan optimality;
- deterministic plans induced by a map;
- an explicit balanced split plan from one source atom to two targets;
- impossibility of representing that plan by a map;
- uniqueness of the atomic split plan and therefore its optimality for every
  finite cost;
- the same obstruction tagged as Y-junction, cone apex, orbifold fixed point,
  and intersecting-strata models;
- a positive 2D-grid-to-1D-line projection model;
- a restricted existence theorem from a balanced deterministic assignment;
- a restricted uniqueness theorem when every positive source atom has one
  admissible link destination.
- canonical rational conditional weights on positive source fibres;
- the minimal branch number as maximum support-fibre cardinality;
- a sharp incidence-rank upper bound and an attained two-exit example;
- `minimalBranchNumber ≤ 1` iff a Monge representation exists for positive
  source atoms;
- a symmetry obstruction to intrinsically labelling one branch as “first”.

The last theorem is a finite combinatorial analogue of link separation. It is
not a proof of local metric twist, measure disintegration, or Monge–Ampère
regularity.

## Atomic Lean tasks

| Task | Statement | Dependencies | Acceptance |
|---|---|---|---|
| F0 | Define finite mass profiles, plans, marginals, costs, optimality and induced plans | none | definitions elaborate without axioms |
| F1 | Construct the one-atom balanced split plan | F0 | both marginals proved by `decide`/simp |
| F2 | Prove the split plan is the unique feasible plan, hence optimal for every cost, but no map induces it | F0–F1 | theorem has no `sorry`; `#print axioms` reports no route-local axiom |
| F3 | Instantiate F2 for Y, cone, orbifold and intersection tags | F2 | four named corollaries |
| F4 | Construct a finite 2D→1D projection plan | F0 | plan is map-induced, target-balanced, and optimal for the explicit projection cost |
| F5 | Build a plan from any balanced assignment | F0 | row and column marginals proved |
| F6 | Prove any supported plan equals the induced plan under a unique-link condition | F0, finite sums | extensional equality theorem |
| F7 | Export theorem/axiom inventory | F1–F6 | route file checks and project `lake build` succeeds |

## M1 finite classification and its limit

For a plan `π`, define

```text
B(π) = max_a #{b | π(a,b) > 0},
R(I) = max_a #{b | incidence(a,b)}.
```

The Lean development proves `B(π) ≤ R(I)` for every plan supported on the
incidence relation. This is sharp on the one-atom/two-exit plan. With all source
atoms positive, `B(π) ≤ 1` if and only if `π` is induced by a map. The normalized
edge masses sum to one on every source fibre and have support exactly the
positive-target set.

The graph-count terminology is not merely definitional: `KGraphColoring`
assigns each positive edge over a source an injective label in `Fin k`, so every
label is a partial graph. Lean proves `B(π) ≤ k` if and only if such a colouring
exists. Thus `B(π)` is the actual least graph-cover multiplicity of the support.

What is canonical is the **unordered weighted incidence fibre**. A graph
enumeration is not intrinsic: the balanced two-exit plan is invariant under an
exit swap with no fixed point, so an equivariant “first branch” cannot exist.
An external order can label branches, but that is data, not geometry.

This strictly extends the old unique-link finite lemma, but it does not exceed
Ahmadpoor–Moameni or Gangbo–McCann as a continuous theorem. M2 therefore remains
blocked rather than being promoted from a finite calibration.

## Continuous tasks intentionally left open

- prove measurability and finiteness of transition multigraphs on a nontrivial
  conically stratified class;
- derive canonical conditional weights at incidence links;
- compare a proposed stratified twist condition theorem-by-theorem with the
  2024 local metric twist preprint;
- derive interface mass balance rather than defining it;
- obtain regularity or codimension bounds for the stratified cut locus;
- prove stability under stratified or measured Gromov–Hausdorff convergence.

No continuous task is marked complete by the finite Lean model. M2 may start
only after identifying an intrinsic measurable invariant that is absent from
finite Euclidean layers and is not implied by existing twist/nonbranching or
RCD theory.

## N0 terminal result: exact finite stability and sharp wall crossing

The N0 problem is now solved at the full strength justified by the finite model.
For the integral `2 × 2` polytope with margins `(2,1)` and `(1,2)`, Lean proves:

1. there are exactly two feasible plans, so the result concerns the optimizer
   selected by cost rather than an assumed support relation;
2. both marginals are strictly positive and every positive support entry has
   the explicit integral support margin `1`;
3. a scalar route-cost parameter `τ` is exactly the objective gap between the
   Monge and split vertices;
4. an entrywise `L∞` perturbation smaller than `|τ|` preserves the selected
   plan and therefore its branch number;
5. at `τ = 0`, every cost neighbourhood contains unique optimizers with branch
   numbers one and two.

The fixed-support lemma is kept separately and is not used to manufacture the
cost-selected conclusion. However, classical finite LP stability and
transportation postoptimality analysis already contain the mathematical
mechanism. N1--N3 are therefore locked indefinitely: measurable stratified
disintegration may restart only after an invariant is found that cannot be
expressed as an LP basis, reduced-cost, or objective-gap condition.

For the molecular project the surviving lesson is precise and useful: retain
multiple semantic-decoder candidates only while their score gap is within a
declared uncertainty radius. A branch can be pruned when its dominance margin
exceeds calibrated score error. This is an application of the theorem, not
evidence for a new continuous OT result.

## N1 terminal result: soft wall, two distinct zero-temperature regimes

Using the exact relative branch costs `(0,τ)`, define the normalized Gibbs law
at positive temperature `ε`. Lean proves:

1. both weights are positive and sum to one;
2. simultaneous relabelling of weights and observables preserves the unlabeled
   expectation, so no artificial “first branch” is introduced;
3. for fixed `τ>0`, the split/Monge ratio is exactly `exp(-τ/ε)`, and the split
   mass tends to zero as `ε→0+`; the negative-gap statement is symmetric;
4. at `τ=0`, both weights are exactly `1/2`;
5. along the singular scaling `τ=λ ε`, the law is exactly logistic and remains
   nontrivial at every positive temperature;
6. the hard branch indicator cannot be uniformly continuous through the wall.

The distinction between fixed-gap convergence and the order-`ε` boundary layer
is the main project-facing result. A semantic decoder should prune using the
dimensionless ratio `gap / calibrated_error`, not the sign of a noisy gap alone.
This is still standard entropic-LP calibration in pure-mathematical terms. N2
remains locked until a genuinely mixed-dimensional, non-polyhedral branch law
is specified.
