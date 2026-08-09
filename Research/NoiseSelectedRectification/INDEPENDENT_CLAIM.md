# Independent mathematical claim boundary

**Status: no independent theorem is certified.** This is the Phase-I research
record for the candidate that originally received proof effort.  The active
Phase-II claim charter is now
[P2_INDEPENDENT_CLAIM.md](P2_INDEPENDENT_CLAIM.md); it preserves the same
nonproper posterior-selection core but fixes a narrower F-side derivation
contract and explicit novelty kill gates.  The earlier OU-viscosity/Brenier-
selection slogan remains an unproved long-range question and is not an active
manuscript claim.

## Provisionally selected candidate

The project will test the theorem P1 stated in
[P1_EXACT_THEOREM_TARGET.md](P1_EXACT_THEOREM_TARGET.md):

> A nonlinear Gaussian inverse problem with a nonproper countable clean
> singular fibre has a complete small-noise posterior-law limit, determined
> by the minimum normal-codimension strata, when an intrinsic
> Gaussian-weighted tube-complexity condition supplies global tightness.
> Branchwise clean asymptotics without such a global condition are
> insufficient, as witnessed by an actual smooth escaping-mass posterior.

This is a statement in finite-dimensional analysis, probability, and Bayesian
inverse problems. It contains no neural-network, optimal-transport, flow
matching, or pharmacology assertion.

## Distinct mathematical leads created by the programme

Three days of proof work has produced more than one *lead*, but time spent is
not a substitute for a theorem-level novelty check.  The following separation
is deliberate: it prevents a collection of local constructions from being
misreported as one finished general theorem.

1. **P1 global posterior-selection theorem — active manuscript candidate.**
   A single intrinsic, Gaussian-weighted geometric integral on a tagged
   countable atlas is intended to imply tightness, the complete ambient
   posterior bounded-Lipschitz limit, and minimum-codimension selection for a
   nonproper variable-rank fibre.  Its asserted gain over local co-area or
   Laplace theory is precisely the *derived global tail plus physical
   reassembly*, not the local `pi/J` coefficient.  It remains unproved.
2. **Countable noncompact witness theorem — certified concrete result,
   originality unchecked.**  The radial countable-circle construction proves
   the full normalized ambient posterior quotient against every bounded
   continuous planar test, with literal source-tube reassembly, a vanishing
   physical complement, and the exact coarea coefficient.  It is not merely a
   per-branch asymptotic.  Its role is currently a nontrivial test case for
   P1; whether that explicit theorem is independently publishable requires a
   comparison with noncompact/countable Laplace results.
3. **Variable-codimension witness theorem — certified concrete result,
   originality unchecked.**  The mixed polynomial witness proves real
   posterior concentration into a codimension-one sheet while its
   codimension-two isolated tube and literal outside region have normalized
   posterior mass tending to zero.  The periodic witness adds a noncompact
   sheet plus countably many isolated branches, a physical Borel allocation,
   a true evidence floor, a cemetery tail, and a derived summable isolated
   Gaussian envelope.  Its literal countable isolated-box integral is now
   proved at `O(epsilon^2)`, and the complete normalized posterior is proved
   to concentrate in every fixed normal neighbourhood of the sheet.  The
   finite posterior laws, with `(s,y/epsilon)` on the sheet and a literal
   cemetery point off it, now converge in bounded-Lipschitz topology to the
   explicit nonconstant-Gram limit law.  A separately formalized
   epsilon-dependent de-rescaling then proves bounded-Lipschitz convergence
   of the original ambient posterior to its sheet-supported `pi/J` limit.
   This is a complete witness theorem, not a general coarea theorem;
   literature exclusion is still required before receiving a novelty label.
4. **Sharp global necessity/escape principle — companion theorem candidate.**
   The smooth escaping-posterior construction shows the right obstruction to a
   branchwise-only argument: every fixed branch can have a clean local
   expansion while normalized mass is not tight without a global geometric
   control.  The existing witness is substantial evidence, but a standalone
   theorem requires a source-level check against countable-maxima and
   asymptotic-set results and a precise class in which its failure is sharp.
5. **Variable-codimension physical allocation — genuine structural lead.**
   The mixed polynomial and periodic witnesses isolate an issue omitted by
   naive “sum over strata” formulas: tube allocations must have normal traces
   and cross-stratum incidence control before local `pi/J` coefficients can be
   reassembled into an ambient law.  The witnesses and their Borel allocations
   are Lean-checked.  A general trace theorem is still open, so this is not yet
   an independent result.
6. **Rank-generic normal-coordinate infrastructure — supporting result.**
   The formal development derives finite-dimensional Borel orthonormal normal
   frames and the exact `sqrt(det(DF DF*))` normal factor, then carries
   anisotropic finite-rank Gaussian tube bounds to actual chart images.  These
   are useful and eliminate real proof gaps, but their ingredients are
   classical differential geometry/co-area theory; they are not a novelty
   claim.

Only item 1 can currently carry a main pure-mathematics paper.  Items 2–5
may become separate propositions only if their exact statements survive the
hostile literature check in `P1_PRIOR_ART_COMPARATOR_MATRIX.md`.  Item 6
belongs in a proof appendix or formal-verification supplement.

## What the current Lean record does and does not provide

The record establishes reusable supporting facts and multiple non-generic
witness theorems:

- fixed-positive-refresh full-branch posterior calibration and selected
  preterminal transport infrastructure;
- local clean-chart normal Gaussian coefficients;
- finite/countable codimension normalization and a tagged-atlas tail theorem:
  once one actual nonnegative integrable geometric field and literal allocated
  cells are supplied, summability and the `N`-then-noise tail are derived,
  rather than assumed branchwise;
- the explicit radial countable-circle witness: for every bounded continuous
  ambient-plane test, the *full* Gaussian posterior quotient converges to the
  normalized countable circle functional, with literal source-tube
  reassembly, vanishing complement, positivity, and constant-one
  normalization checked in Lean;
- an actual smooth escaping-mass posterior counterexample to invalid
  one-branch or branchwise-only arguments.
- a second nonproper mixed-codimension witness
  \(F(x,y)=(y\sin(\pi x),y(y-1))\), whose literal Borel sheet-plus-countable-
  isolated allocation and true low-energy cemetery gap are Lean-checked.

It does **not** prove P1's intrinsic geometric envelope for the stated
nonlinear countably clean class, construct a general limiting measure from
that class, or establish that the positive and negative witnesses give a sharp
generic condition.  The radial example now has an explicit fixed chart radius,
disjoint chart images, near-level coverage, and a global polynomial normal
remainder field `L_n = 200 r_n^3`; its radial source-weighted displayed tail
is formally summable.  The escaping example violates the zero-dimensional
displayed-complexity series for every fixed atlas.  The radial witness now
also has its literal Euclidean `pi/J` coefficient and exact ambient posterior
test limit. These facts still do not supply a measurable tube-coordinate
integration or coarea disintegration for an *arbitrary* countably clean
fibre. `P1QuadraticNormalEnvelope.lean` proves the reusable pointwise
nonlinear-likelihood half of that bridge from a linear scale and a quadratic
remainder. `P1RadialFixedAtlasLikelihoodEnvelope.lean` instantiates it for
the actual radial fixed-atlas midpoint residual with explicit `a_n`, `L_n`,
and chart radius, and now integrates that continuous real likelihood across
the complete fixed normal window with an explicit `O(epsilon/a_n)` factor.
`P1GaussianNormalProfile.lean` then supplies the exact
normalized normal-density integral needed by a genuine chartwise bound, but
the measurable all-chart assembly is still open. The existing
Tannery/selector modules are covered mathematics once their majorant is
supplied.

The independent non-radial test case is now `P1ParabolicTubeChart.lean`:
the parabolic fibre has a global bijective tube chart with Lean-checked
Fréchet determinant one, exact normal likelihood, exact level-window
coverage, and an integrable tangential-normal profile.  The chart is now
also proved Lebesgue-volume preserving by a measurable skew-product argument,
so the coordinate profile transports to an integrable **ambient** nonlinear
likelihood and its normal mass is exactly `sqrt(2 pi) * epsilon`.  This
prevents the radial circle from being the only concrete geometry, but it is
an instance, not a general tube/co-area theorem or a derivation of variable
`pi/J` complexity from intrinsic hypotheses.

`P1TwoVariableTubeJacobian.lean` separately packages the exact general
two-dimensional change-of-variables bridge: a chart with a real Fréchet
derivative and global bijectivity transports integrals and integrability with
the literal `|det D chart|` factor.  Its local form works on each measurable,
injective tube rather than requiring a global image.  The parabolic proof
uses it at `J=1`; `P1VariableJacobianTubeChart.lean` verifies a nonlinear
clean example with `J(s)=exp(s)`, where the exact reciprocal normal scale is
the chart Jacobian, the actual Gaussian `pi/J` fibre coefficient is
integrable, and the complete ambient prior–likelihood is controlled by that
literal fibre coefficient times the exact `sqrt(2 pi) epsilon` normal mass
via the same transport. `P1OneDimensionalNormalMass.lean` extracts the
corresponding nonlinear normal-window calculation from a true residual lower
bound (or a proved quadratic remainder), and the radial fixed atlas now calls
that reusable theorem. These are trusted analytical checks, not an
originality claim; the open work is to derive such charts and countable
complexity from the proposed intrinsic hypotheses.

`P1TwoVariableTubeNormalEnvelope.lean` then combines the local Jacobian
formula with a genuine nonlinear residual lower bound and an integrable
tangential factor, proving the ambient fixed-window mass bound with its
explicit normal factor.  The variable-J example calls this theorem on its
actual chart.  Consequently the current open gap is not an omitted one-chart
Fubini/Jacobian calculation; it is the derivation and summation of those
actual chart hypotheses for a general nonproper countably clean fibre,
including physical allocation traces and cross-stratum incidences.
Its budget-normalized corollary isolates the precise missing assertion for
each chart: an actual tangential integral must be bounded by the displayed
radius, overlap, and Gaussian-weighted-volume terms.  No chart-envelope
summability is assumed at this point.

## Active falsification gates

P1 is immediately retired as a manuscript claim if any of these occurs:

1. Barbe's asymptotic-set theorem, a co-area/tube theorem, or a
   singular-learning theorem implies the final displayed P1 statement.
2. The proposed Gaussian-weighted tube complexity is only a renaming of an
   assumed summable chart majorant.
3. No smooth Gaussian posterior can realize loss of tightness once the
   global condition is removed.
4. The radial countable-circle family cannot satisfy the intrinsic hypotheses
   without inserting its known coefficient series by hand.

The required comparison table and sources are in
[P1_PRIOR_ART_COMPARATOR_MATRIX.md](P1_PRIOR_ART_COMPARATOR_MATRIX.md).

## Deferred ideas

The following remain research questions only and may not be described as
results, mechanisms, or submission claims:

- convergence of OU-smoothed rectification to a Brenier map;
- a nonlinear generator, semigroup, strict dissipation law, or annealing
  theorem;
- deterministic regular Lagrangian flow for the terminal posterior field;
- any conclusion from a missing c -> 0 or terminal two-parameter limit.

They can be reconsidered only after P1 or another selected theorem closes and
after a fresh theorem-level prior-art comparison.
