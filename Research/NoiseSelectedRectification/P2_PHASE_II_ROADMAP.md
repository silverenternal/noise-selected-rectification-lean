# Phase II roadmap: nonproper Gaussian residual selection

## Status and discipline

Phase I is closed: it gives a profile-specific nonperiodic posterior-selection
theorem, a genuine escape witness, and a checked Lean boundary for the
algebraic and finite/countable assembly components used there. Phase II does
**not** relabel that result as a general coarea theorem.

The Phase-II objective is the precise theorem below. It is a research target,
not a theorem, until every listed analytic bridge has been proved or a
counterexample forces a narrower statement.

The active independent-claim charter is
[P2_INDEPENDENT_CLAIM.md](P2_INDEPENDENT_CLAIM.md), and the executable proof
order is [todo.json](todo.json).  They supersede the older broad P1 planning
record for Phase-II work: this roadmap supplies geometric background, while
the charter fixes what may actually be claimed and the conditions that retire
that claim.

## Candidate object

Let F : R^d -> R^m be C^2, fix y : R^m, and write

~~~
mu_epsilon(dx) proportional to exp(-|x|^2/2)
                         exp(-|F(x)-y|^2/(2 epsilon^2)) dx.
~~~

The intended zero fibre is a disjoint countable union of embedded strata
Sigma = F^(-1){y} = disjointUnion S_alpha. At s in S_alpha, its normal
codimension is r_alpha, and the normal derivative is the restriction

~~~
A_alpha(s) = DF(s)|N_s S_alpha,
J_alpha(s) = sqrt(det(A_alpha(s)^* A_alpha(s))).
~~~

The target law selects r_* = min_alpha r_alpha and has numerator

~~~
sum_{r_alpha = r_*} exp(-|s|^2/2) / J_alpha(s)
  * HausdorffMeasure_(d-r_*) on S_alpha.
~~~

The theorem must prove, rather than assume, its finite positive normalization,
the evidence asymptotic, tightness, and bounded-Lipschitz convergence.

The order in this Gram factor is essential.  For a stratum of codimension
r_alpha below the output dimension m, DF(s) DF(s)^* is singular and its
ordinary determinant vanishes.  Equivalently, J_alpha is the product of the
nonzero singular values of the normal restriction (the square root of the
corresponding pseudo-determinant).  Only in the full-output submersion case
r_alpha = m may it be written as sqrt(det(DF(s) DF(s)^*)).

## F-side geometry package to test

The candidate class must use the following *intrinsic* fields. They are
properties of F and its literal fibre, not an input enumeration of chart
weights or a posterior conclusion.

1. **Normal rank and scale.** On every stratum, A_alpha(s) is injective;
   sigma_alpha(s) is its smallest normal singular value. The measurable lower
   scale is derived from this restriction, not independently chosen.
2. **Normal reach/curvature budget.** A measurable tau_alpha(s)>0 is a radius
   on which the Euclidean normal offset is unique within the relevant stratum
   and the Taylor remainder is bounded by K_alpha(s)|v|^2. Its usable radius
   is at most min(tau_alpha(s), sigma_alpha(s)/(2(K_alpha(s)+1))).
3. **Cross-stratum incidence control.** The first Phase-II theorem uses the
   strict subclass in which distinct strata have pairwise disjoint usable
   normal-neighbourhood images.  This is a condition on literal fibre
   geometry, not an unproved least-index atlas convention.  A later overlap
   extension must derive its own canonical physical trace and is not silently
   included in the initial theorem class.
4. **Near-level nonescape.** For one delta>0, the literal residual sublevel
   {x : |F(x)-y| < delta} lies in the union of the usable normal
   neighbourhoods. Thus a low-energy channel at infinity cannot be hidden
   outside the fibre geometry.
5. **Intrinsic Gaussian complexity.** For a displayed exponent q justified by
   the tube estimates, require integrability over the actual strata of

   ~~~
   exp(-|s|^2/2) / J_alpha(s)
   * [1 + tau_alpha(s)^(-q)
        + ((K_alpha(s)+1)/sigma_alpha(s))^q
        + ((K_alpha(s)+1)/sigma_alpha(s)^2)^q].
   ~~~

   This is a single geometric integral. It is not a Summable field, not a
   chart-majorant sequence, and not a posterior-tail assumption.

The exact measurability and the weakest useful exponent remain P2-G0 proof
obligations. If one of these fields cannot be derived or stated without
hidden chart data, that failure narrows or kills the target class.

The current standalone formulation, its target coefficient, and its explicit
non-conclusions are fixed in [P2_G0_EXACT_CLASS.md](P2_G0_EXACT_CLASS.md).
That document is the P2-G0 source of truth; later modules may not replace its
physical-incidence or near-level-nonescape clauses with an atlas certificate.

## The two independent proof tracks

~~~
P2-G0 exact class + falsification
   ├─ P2-G1 actual normal-chart derivative / Gram-volume identity
   └─ P2-G2 canonical physical allocation, incidence, Gaussian tails
          └─ P2-G3 local rescaling + Tannery + BL posterior law

P2-R0 radial full-branch c -> 0 quotient
   └─ P2-R1 actual terminal characteristic by common L1 envelope
~~~

P2-R0/R1 are a hard calibration of the conditional-velocity programme. They
do not supply a proof of P2-G3; conversely, P2-G3 does not imply an ODE, RLF,
generator, or Brenier-selection theorem.

## Concrete falsification gates

- The published nonperiodic profile must satisfy the package without inserting
  a precomputed root series.
- The mixed polynomial witness must exhibit the minimum-codimension selection
  clause.
- The radial countable-circle witness must obtain its radius, curvature,
  normal scale, and Gaussian complexity from its literal geometry; importing
  its already-known coefficient series is not an instantiation.
- The escaping residual H(x)=exp(-x^2/2) sin(pi x) must fail a named global
  field (uniform normal scale, usable radius, or intrinsic complexity), and
  its failure must explain the actual loss of posterior tightness.
- The single-sheet residual

  ~~~
  Q(x,y) = y [1 - (1 - exp(-x^2)) exp(-(y-1)^2)]
  ~~~

  must fail the literal near-level nonescape field despite having exactly the
  zero fibre y = 0 and a normal derivative bounded below by 1 - exp(-1).
  `P2NearLevelGapCounterexample.lean` formalizes this sharper obstruction.

## Formalization order

P1LocalNormalChartCoV.lean, P1RectangularNormalGram.lean, the
finite/countable normal-mass modules, and P1CertifiedPhysicalAtlasTheorem.lean
are supporting results only. They become Phase-II parents after a handwritten
proof determines which hypotheses of the new F-side package imply their
certificate inputs. No axiom, sorry, opaque analytic bridge, or externally
named coarea theorem may be used to close the gap.

For the radial track, fixed-positive-refresh, midpoint, finite-branch, or
fixed-centre facts are admissible lemmas only. The Phase-II conclusion must
control one genuine posterior quotient under one physical countable
decomposition.

The local determinant direction and the exact P1 reuse boundary are fixed in
[P2_G1_PROOF_MAP.md](P2_G1_PROOF_MAP.md): the direct normal-residual map has
leading factor `J`, but the inverse residual chart used in the posterior
integral has `1/J`.  A full-output submersion chart is not a variable-rank
substitute.

The radial task has its own proof map in
[P2_R0_R1_PROOF_MAP.md](P2_R0_R1_PROOF_MAP.md).  In particular, the existing
adaptive source-tail estimate and compact kernel bridge have an incompatible
`exp(1/c)` multiplier, so P2-R0 requires a new target-sensitive moving source
partition rather than a repackaging of the present truncation argument.

The noncompact assembly route is fixed in
[P2_G2_PROOF_MAP.md](P2_G2_PROOF_MAP.md).  On the profile calibration,
countability, bounded-set local finiteness, the disjoint-interval Gaussian
tail, literal rank-two branch mass, and selected-sheet first-order evidence
floor are now formal consequences of one ambient density and literal
geometry.  The literal complement's real-density exponential remainder and
its normalized posterior decay are now closed against the selected-sheet
evidence floor; the literal countable-root `O(epsilon^2)` contribution is
also closed at posterior scale. `P2ProfileSheetObservable.lean` closes the
bounded-continuous selected-sheet numerator DCT and exact closed-strip
change-of-variables identity for the same ambient density. The shared
physical three-piece assembly now also closes the profile's true global
evidence and bounded-continuous posterior-expectation quotient.
`P2ProfilePosteriorMeasure.lean` constructs the actual finite-noise posterior
probability measures, constructs the ambient limit as the pushforward of the
normalized rescaled-sheet law through `(s,u) ↦ (s,0)`, and proves its named
bounded-Lipschitz convergence.  This completes the profile calibration only;
it is not the arbitrary nonlinear theorem.
`P2ProfileSheetBoundary.lean` proves that the closed/strict discrepancy is
precisely a null physical boundary and transports those limits to the strict
root-disjoint allocation.  The next open quantitative step is the
corresponding general geometric assembly; it must not be hidden by swapping
the strict physical allocation for an atlas convention.

One hidden prerequisite has now been closed rather than assumed:
`P2ProfileSharedAllocation.lean` derives a single tube radius for both the
countable rank-two mass bound and the literal complement energy gap. The
derivation uses the original local coercivity in the annulus exposed by
shrinking a tube and the exterior gap beyond the original radius. Therefore
the next likelihood and observable remainders can be built on one genuine
partition instead of combining unrelated existential radii.

The first P2-G0 failure theorem is already recorded separately:
`P2NearLevelGapCounterexample.lean` proves the exact zero fibre, the
uniformly positive normal derivative, a fixed-height residual sequence tending
to zero, and the failure of every positive residual barrier outside the stated
sheet strip.  It closes one falsification gate only; it does not supply the
general F-side class or any posterior convergence theorem.

## Promotion rule

Promote a theorem only after:

1. its exact statement and every global hypothesis are written in standalone
   mathematical language;
2. the Lean dependency boundary has no user axiom or proof placeholder;
3. all non-formal integration/coarea results are named with their hypotheses
   instantiated in the human proof; and
4. the final theorem, not its ingredients, has passed a source-level
   comparator check.
