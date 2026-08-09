# P1 exact theorem target: countably clean Gaussian posterior limits

**Status: Phase-I technical inventory; not a theorem and not the active
Phase-II class definition.** This document records the chart-level analytic
obligations exposed during the first generalization attempt.  The active
Phase-II route is [P2_PHASE_II_ROADMAP.md](P2_PHASE_II_ROADMAP.md): it must
derive these chart/allocation inputs from a standalone residual-geometry
package, or narrow the theorem when that derivation fails.  In particular,
the chart-indexed assumptions below must not be copied unchanged into a
claimed F-side theorem class.

The document deliberately does not use the words “selection”, “Flow Theory”,
“Brenier”, or “rectification” in the candidate theorem statement.

## Model and limiting object

Let F : R^d -> R^m be C^3, let y in R^m, and let the prior have strictly
positive density pi(x) = Z_pi^(-1) exp(-V(x)) with Gaussian tails (the first
theorem may take V(x)=|x|^2/2). For epsilon > 0, put

    K_epsilon(z) = (2 pi epsilon^2)^(-m/2) exp(-|z|^2/(2 epsilon^2))
    mu_epsilon(dx) = pi(x) K_epsilon(F(x)-y) dx / Z_epsilon.

The fibre is a disjoint countable union

    F^(-1){y} = disjointUnion_{j in J} S_j,

where every S_j is an embedded C^3 submanifold. Write r_j for its normal
codimension and require rank DF(s) = r_j = codim S_j for s in S_j. In a normal
chart at s, let A_j(s) be the normal derivative of F, and set

    J_j(s) = sqrt(det(A_j(s)^* A_j(s))).

For a positive-codimension stratum choose a **certified measurable lower
normal scale** `a_j(s)>0` satisfying

    a_j(s) |v| <= |A_j(s)v|  for every normal v.

The canonical choice is `inf_{|v|=1}|A_j(s)v|`, but equality with that
smallest singular value is not needed and must not be silently assumed by a
formal implementation. Use the convention `a_j(s)=1` when `r_j=0`.
Finite-dimensional injectivity makes a positive canonical choice available;
the certificate must prove the displayed lower bound for whichever measurable
choice it uses. The theorem needs such a lower scale separately from `J_j`:
in codimension at least two, the Gram factor controls only the product of
singular values and cannot by itself control a normal window.

Let r_* = min_j r_j. The proposed limiting finite measure is

    nu_* = sum_{j : r_j=r_*} (2 pi)^((r_*-m)/2)
           (pi(s)/J_j(s)) H^(d-r_*)|S_j,

and A_* = nu_*(R^d).

### Target-measure boundary

`nu_*` is the small-noise **residual posterior** determined by the ambient
Gaussian likelihood, hence it carries the coarea factor `pi/J`.  It is not a
graph-lifted reduced posterior obtained by first eliminating a state variable.
This distinction is now a hard theorem-statement requirement because
Cottom--Olsson (arXiv:2606.09594, Assumption 2 and Theorem 1) proves the
single-regular-graph residual limit and shows that an additional determinant
correction is needed when the desired target is instead the graph lift.  Any
P1 extension must preserve this target choice on every stratum and must not
claim invariance under arbitrary residual reparameterizations.

## Admissible countably clean fibre hypotheses

The theorem must state an intrinsic, checkable class. The first candidate is
the following; weakening any item is a separate theorem, not an implicit
generalisation.

1. **Uniform clean tubular normal form.** Each S_j has a countable,
   Borel-indexed atlas of genuine `C^2` tube diffeomorphisms (measurability is
   for selecting/charting the countable family, not a substitute for chart
   differentiability). On every chart cell `C_i ⊆ S_{alpha(i)}` the radius
   `rho_i(s)>0` and normal coordinates satisfy
   `F(Phi_i(s,v))-y = A_i(s)v + R_i(s,v)`, with an injective `A_i(s)` and a
   quadratic remainder controlled by a measurable local geometry field
   `L_i(s)`. The chart Jacobians, `J_i`, and the certified lower normal scale
   `a_i` have
   the same measurable control field. The charts are **Hausdorff-normalized**:
   `Phi_i(s,0)=s` and their ambient volume Jacobian satisfies
   `j_{Phi_i}(s,0)=1` for H^(d-r_i)-almost every base point, with the base
   measure being the displayed intrinsic Hausdorff measure and the normal
   coordinates orthonormal. Without this condition the proposed leading
   measure is instead `pi(s) j_{Phi_i}(s,0)/J_i(s) dH`, so the displayed
   `pi/J` formula would be false. The actual local distortion
   `D_i(s)` is the supremum of the prior-times-chart-Jacobian ratio over the
   effective tube, relative to `pi(s)`, and is a Borel finite field chartwise.
   The
   complexity field uses the safe distortion
   `D_i^sharp(s) = max(1, D_i(s))`.  This explicit maximum is necessary
   unless the chart construction separately proves its Hausdorff-normal
   normalization `j_{Phi_i}(s,0)=1`: a raw distortion supremum need not
   control the zero-normal coefficient `pi(s)/J_i(s)`.  The pulled-back
   overlap multiplicity is also required to satisfy `o_i(s) >= 1` on every
   live chart cell. The usable radius is the effective radius
   `min(rho_i(s), a_i(s)/(2(L_i(s)+1)))`, so the quadratic remainder cannot
   erase the linear normal scale. This is the nonlinear clean-fibre input; it
   is not a full-rank co-area assumption.
2. **Near-level-set coverage.** For some delta>0, every point of
   F^(-1)(B(y,delta)) lies in one of these normal tubes. The tube-cover
   overlap has measurable multiplicity o(x). Thus there are no unrecorded
   approximate fibres at infinity.
3. **Allocated normal traces and incidence.** Choose a countable chart cover
   `C_i` of each stratum and a Borel allocation `B_i` of the *literal*
   physical tube union. On every chart its pulled-back allocation indicator
   has an almost-everywhere normal trace

       1_{B_i}(Phi_i(s, epsilon A_i(s)^+ w)) -> b_i(s).

   With `b_i=0` off `C_i`, these traces must satisfy the base-point
   partition identity

       sum_{i : s in C_i, r_i=r_j} b_i(s) = 1

   for `H^(d-r_j)`-a.e. `s in S_j`. This identity, not merely a list of
   individual trace limits, turns overlapping chartwise `b_i*pi/J_i`
   coefficients back into the one fibre measure displayed above. When tubes
   from distinct strata meet at the epsilon scale, either resolve the meeting by
   one common local normal model or prove that its scaled likelihood mass is
   o(epsilon^(r_*-m)). A least-index allocation without these facts is not an
   admissible substitute: its discontinuous boundary may duplicate, erase,
   or otherwise change a leading coefficient.
4. **Intrinsic Gaussian complexity on the tagged atlas.** The physical
   strata index and chart index are distinct. Choose countably many
   relatively compact cells `C_i` with `C_i ⊆ S_{alpha(i)}`; write
   `r_i=r_{alpha(i)}`, and put the direct-sum measure

       lambda = sum_i H^(d-r_i)|C_i

   on the tagged space `C = disjointUnion_i C_i`. For one explicit natural
   q >= 1, the Borel field

       G_q(i,s) = pi(s)/J_i(s) * o_i(s) * D_i^sharp(s)
                * (1 + rho_eff,i(s)^(-q)
                   + ((L_i(s)+1)/a_i(s))^q
                   + ((L_i(s)+1)/a_i(s)^2)^q)

   is lambda-integrable. Here `o_i` is the literal overlap count pulled back
   to the live cell, and `D_i^sharp=max(1,D_i)`. The proof must derive a
   common likelihood envelope from this one displayed geometric integral. It
   may not add a branchwise Summable majorant as a new hypothesis. The
   allocation traces in item 3, not this tagged integral alone, reassemble
   the leading coefficients back onto the physical `S_j` measure defining
   `nu_*`. A dimension-dependent lower bound on `q` may be imposed only if a
   displayed quantitative lemma uses it; the present tail and local DCT
   contract uses the listed costs themselves and does not justify an
   unexplained `q>d+m+4` threshold.
5. **Positive leading mass.** 0 < A_* < infinity; higher-codimension
   components have finite corresponding Gaussian coefficient mass. For the
   Banach-observable extension, impose the same condition with the stated
   observable growth weight.

The radial countable-circle family is required to satisfy these hypotheses
from its actual radii, tubular geometry, Jacobians, overlap, distortion, and
Gaussian weight. Feeding its already-proved coefficient series into item 3
does not count as an instantiation.

## Proposed theorem

> **Theorem P1 (target; unproved).** Under the admissible countably clean
> fibre hypotheses, epsilon^(m-r_*) Z_epsilon -> A_* and
> mu_epsilon => nu_*/A_* in bounded-Lipschitz distance. Equivalently, for
> every bounded Lipschitz f,
>
>     integral f d mu_epsilon -> A_*^(-1) integral f d nu_*.
>
> If B is a separable Banach space and g : R^d -> B is continuous with the
> explicitly stated Gaussian-complexity growth bound, then
>
>     integral g d mu_epsilon -> A_*^(-1) integral g d nu_*
>
> in B. Components of normal codimension strictly larger than r_* carry
> asymptotically zero posterior mass.

The first proof may establish bounded-Lipschitz convergence before any
Wasserstein upgrade. A Wasserstein-p statement is permitted only after a
separate p-moment envelope is proved from the same geometry.

## Sharpness target

The companion negative theorem must use a genuine smooth Gaussian posterior,
not a logical sequence. It must construct a smooth F : R -> R with a
countable clean zero fibre whose local branch asymptotics exist, but whose
weighted tube complexity diverges. The normalized mu_epsilon must then either
lose tightness or have a non-branch residual term along a sequence
epsilon_k -> 0. It is not enough to show that a proof based on dominated
convergence fails.

The expected construction uses separated shrinking neighbourhoods of integers
with simultaneously controlled zero slopes and widths. Before it is accepted,
prove that the displayed F is globally C^3, its zero fibre is exactly the
declared family, and the bad normalized behaviour comes from the actual
likelihood integral.

## Explicit non-claims

- The theorem does not assert that every singular fibre obeys the hypotheses.
- It does not identify a posterior velocity, a regular Lagrangian flow, a
  Brenier map, or a neural-network mechanism.
- It does not claim that G_q is necessary in its displayed form. The sharpness
  result only shows that branchwise clean asymptotics without a global
  tightness mechanism are insufficient.
- It is not proved by the existing Lean selector/Tannery modules, which take
  the relevant common majorant as an input.

## Proof decomposition

1. Establish one-chart normal Laplace expansion with a quantitative remainder
   controlled by rho_j, a_j, L_j, and J_j.
2. Use allocation traces and a cross-stratum incidence estimate to turn local
   charts into literal allocated posterior pieces; then sum their quantitative
   remainders using G_q, including overlaps and the near-level-set complement.
3. Apply the result to bounded-Lipschitz test functions to obtain actual
   posterior-law convergence; derive the Banach observable statement only
   after its growth envelope is established.
4. Prove the smooth escaping-mass counterexample and verify it is outside the
   intrinsic-complexity class for a geometric, not tautological, reason.
5. Instantiate every hypothesis for the radial countable-circle family.

The Lean development should formalize the finite/countable normalization and
test-function assembly only after the handwritten analytic bridge in steps
1--2 has been independently checked. No missing analytic bridge may be
represented by an axiom, sorry, or an assumed Summable theorem named as P1.

### Current formal dimension boundary

The active Lean COV/normal-mass assembly is now split into four certified
layers: dimension-polymorphic square-chart COV in
`P1FiniteDimensionalTubeJacobian.lean`; the existing planar one-normal chart
assembly; a two-independent-normal product calculation in
`P1TwoNormalGaussianMass.lean` whose literal nonlinear energy lower bound
gives the honest `epsilon^2/(a_1 a_2)` mass scale; and the correct
rectangular linear factor in `P1RectangularNormalGram.lean`.
`normalGramFactor A = LinearMap.normDet A = sqrt(det(A^* A))` is positive
for an injective normal derivative, and its linear image satisfies the exact
Euclidean-Hausdorff area formula.  It is also the product of the normal
singular values.  Thus no square ambient determinant is being substituted for
the P1 factor.  This is meaningful codimension progress, but
it is **not** a proof of the displayed `(\mathbb R^d\to\mathbb R^m)`,
variable-codimension theorem: a linear Gram identity is not a nonlinear
coarea formula, and the two-normal result does not yet construct or integrate
a general normal bundle. Completing P1 still requires a multi-normal
normal-bundle/coarea bridge with `(\epsilon^{m-r_*})` normalization, or an
explicit narrowing of the theorem statement. No document or submission may
use the general target as if this extension were already certified.

### Spectral-scale repair

The 2026-08-05 rectangular audit found and repaired a genuine statement-level
gap. In codimension `r >= 2`, fixing `J = prod sigma_k` does not prevent
`sigma_min` from tending to zero while another singular value grows. A
quadratic remainder is controlled on a physical window proportional to a
certified lower scale `a <= sigma_min` divided by `(L+1)`, while after the
anisotropic substitution `w=A_s v/epsilon` its remainder contains the
further scale `epsilon(L+1)/a^2`. Thus `J` cannot pay for countable normal
localization or rescaled domination by itself. Nor can separate integrability
of `a_j^(-q)` and `L_j^q`: the geometric condition needs the coupled physical
and rescaled costs, plus the actual chart/prior distortion `D_j`. P1 records
those quantities rather than an artificial chart-envelope assumption. The
radial witness is checked against this conservative strengthened condition.

## Formal progress and remaining boundary

Three trusted modules now separate the logical parts of this plan:

- `P1IntrinsicTubeBudget.lean` defines a tube budget from normal radius,
  normal-Jacobian lower bound, Gaussian-weighted tangential size, and overlap
  multiplicity. Its `UniformTubeGeometryRegime` derives exponential budget
  decay from separate factorwise radius/Jacobian/overlap/tangential estimates,
  then feeds `CountableCleanChartFamily`; it does not add
  `envelopeMass_summable` as primitive data.
  Its `PointwiseGaussianEnvelope` interface now also derives the required
  integrated chart bound from one pointwise local estimate against a single
  integrable reference density of mass at most one.  Thus the open nonlinear
  step is an explicit normal-coordinate inequality, not an untracked
  `chartEnvelopeMass` hypothesis.
- `P1CountablePosteriorLaw.lean` upgrades a derived simultaneous branch bound
  to `l1`/total-variation convergence and convergence against all bounded
  observables on the discrete branch space. `P1GeometricPosteriorLaw.lean`
  composes this with the factorwise tube certificate and separately proves
  eventual nonnegativity and unit total of the normalized localized weights;
  it is therefore a genuine discrete probability-law result, not merely
  signed `l1` convergence.
- `P1RadialCircleBranchLaw.lean` first instantiates the law-level architecture
  for the genuinely infinite positive midpoint-caustic-circle tail.
  `P1FullRadialTubeLaw.lean` then reindexes the finite negative physical
  prefix and that tail into one countable branch space, proves total-variation
  convergence and bounded-observable convergence for the complete physical
  tube law, and identifies its finite-noise total *exactly* with the measurable
  source-tube contribution of the planar posterior. Its summable envelope
  comes from actual circle radii, physical tube likelihood, normal-profile
  control, and the retained `exp(-r_n^2/8)` source Gaussian factor; it is not
  a supplied coefficient series. It also proves that the remaining non-tube
  scalar mass—and hence the complement contribution of every bounded test—
  tends to zero.
- `P1RadialObservableTubeLaw.lean` now upgrades the actual finite-noise
  normal-coordinate numerator on each physical circle from the constant test
  to every bounded continuous **radial** test.  It proves the limit against
  `f(r+epsilon*u)` with the same contracted-centre majorant and moving tube
  cutoff.  This is a genuine numerator calculation, but its radial restriction
  means that it is only a one-circle radial-pushforward result.
- `P1PlanarObservableTubeLaw.lean` removes that **local** radial restriction:
  for every bounded continuous planar test it proves the moving-cutoff
  numerator limit first on a fixed source-tube ray and then after a fully
  formal angular product integral over one whole physical circle.  The result
  uses the actual source coordinate `causticTubeCoordinate(r,(phi,epsilon*u))`
  and the contracted-centre likelihood.  Its remaining boundary is global,
  not local: the test-weighted coordinate integral has not yet been bridged
  back to the source-annulus set integral, nor summed with a simultaneous
  countable-circle error estimate.
- `P1PlanarObservableSourceBridge.lean` now proves the complete **one-circle
  finite-noise source bridge** for every continuous planar test: actual
  Gaussian source-annulus integral, Lebesgue density, polar coordinates,
  explicit Fubini integrability, and affine normal rescaling are exact
  identities.  It also proves the periodic angular-domain equivalence and an
  explicit Fubini equality to the existing product-measure DCT numerator.
  The remaining issue is no longer a per-circle coordinate bridge; it is a
  simultaneous countable-circle tail/error estimate.
- `P1PlanarPosteriorLaw.lean` closes the ambient-test calculation for the
  **specific radial witness**.  For every bounded continuous planar test it
  proves the branchwise source-to-coordinate identity, derives a test-norm
  times the existing scalar geometric majorant (rather than assuming a new
  test-tail envelope), reassembles the countable branch series as the literal
  measurable source-tube union, and splits the full source numerator from its
  retained complement.  After proving that complement vanishes and retaining
  the independently calibrated positive true denominator, it obtains the
  exact full-posterior quotient limit.  The constant-one test is separately
  shown to evaluate to one after the same physical normalization.  This is an
  ambient posterior test theorem for the radial witness, not merely a
  branch-label statement.
- `P1RadialIntrinsicGeometry.lean` independently proves the actual
  consecutive-circle separation and a canonical positive annular tube scale
  below that separation.  It couples this radius to the actual midpoint
  normal linear scale, proves a uniform positive lower bound for their
  product, obtains a summable Gaussian/nondegeneracy kernel budget directly
  from those factors, and imports the genuine per-circle nonlinear normal
  window from the quadratic-remainder calculation.  It has **not** yet
  supplied a quantitative all-circle remainder/window bound, the polynomial
  Gaussian tails, overlap/coverage, or the resulting full displayed `G_q`
  condition.
- `P1RadialGeometricBudget.lean` converts those actual factors into the
  generic `GaussianTubeGeometry` data with the genuine radius-weighted
  Gaussian tangential term.  Its budget is bounded by the separately
  formalized source-first-moment tail
  `sqrt(R_n) exp(-R_n/2)`, and is therefore summable without importing the
  posterior coefficient series.  This closes the radial Gaussian-tail part
  of the proposed complexity calculation, but not the nonlinear
  remainder/coverage/chart-envelope bridge.
- `P1RadialUniformNormalEnvelope.lean` closes the **adaptive radial
  normal-coordinate** part that was previously only circlewise.  For the
  actual positive `kappa = pi` circles, both compact and Gaussian pieces of
  every rescaled adaptive-tube likelihood are bounded by one
  branch-independent integrable normal density.  The remaining prefactor is
  the true `r_n exp(-r_n^2/8)` source/tangential term, and Lean proves that
  these prefactors are summable.  This is a literal pointwise, countably
  summable prelimit normal envelope based on physical adaptive squared-radius
  tubes and uniform coercivity, not a supplied envelope-mass sequence.  It
  does **not** claim that the epsilon-dependent adaptive tubes already form
  the fixed `rho_j,L_j` atlas required by the displayed general theorem.
  The same file now packages the literal adaptive normal profiles, their
  circle limits, and their actual prelimit envelopes as an
  `IntrinsicCleanChartFamily`; the physical annular radius and normal scale
  give a concrete `GaussianTubeCertificate` and a derived summable
  chart-envelope sequence.  Hence the generic countable selector is really
  instantiated on this noncompact positive tail rather than merely compared
  to a separately proved series.  This certification remains a radial
  adaptive-chart result, not the still-open arbitrary-fibre theorem.
- `P1RadialFixedAtlasGeometry.lean` now supplies the first genuinely
  **noise-independent fixed-atlas** facts for that witness.  Every positive
  circle has the explicit radial normal radius `1/(8 r_n)`, whose inverse is
  exactly the linear geometric cost `8 r_n`; its literal normal-coordinate
  image lies in the fixed squared-radius half-spacing annulus, and distinct
  chart images are disjoint.  Lean also proves that every fixed polynomial
  power of this inverse radius is summable against the literal Gaussian circle
  tail.  Finally, the exact zero-refresh midpoint energy identity and global
  phase separation show that the literal preimage of a fixed small output
  ball lies in the origin core together with the all-integer fixed annuli.
  Thus radius shrinkage, overlap, and near-level coverage are not the
  obstruction to the radial `G_q` condition.
- `P1RadialFixedAtlasQuantitativeRemainder.lean` closes the remaining
  **radial fixed-remainder calculation**.  On every literal fixed chart it
  proves the actual circle-uniform estimate

      ||M((r_n+h)/r_n x)-M(x)-DM_x[(h/r_n)x]||
          <= 200 r_n^3 |h|^2,
      |h| <= 1/(8r_n).

  Hence `L_n = 200 r_n^3` is an explicit polynomial field, not a circlewise
  compactness choice. Lean also proves the source/tangential Gaussian costs
  of `rho_n^(-q)` and of the repaired coupled normal-window factor
  `((L_n+1)/a_n)^q`; the radial displayed tail is summable. This is a
  fixed-atlas calculation for the positive radial tail.
  `P1RadialLiteralCoareaCoefficient.lean` now separately identifies the
  radial axis normal factor and derives its literal `pi/J` coefficient.  This
  is not yet the general nonlinear `G_q => pointwise chart envelope` theorem
  or a nonlinear normal-bundle/coarea disintegration.
- `P1QuadraticNormalEnvelope.lean` supplies the reusable analytic atom behind
  that remaining general step.  In arbitrary normed normal/output spaces it
  proves that a lower linear normal scale `a`, a quadratic residual bound
  `L ||v||^2`, and the explicit window `||v|| <= a/(2(L+1))` force
  `||F(v)|| >= a||v||/2`; the *actual nonlinear* Gaussian likelihood is then
  pointwise bounded by the corresponding linear Gaussian.  This removes the
  hidden “local envelope” leap, but it does not yet supply tube-coordinate
  Jacobian integration, a measurable all-chart construction, or `pi/J`.
- `P1CountablePlanarTubeMass.lean` now consumes that atom as a
  `QuadraticPlanarTubeRefinement` of a **real** countable planar atlas.  It
  restricts each literal chart, derivative, likelihood, and tangential domain
  to `min(rho_i, a_i/(2(L_i+1)))`; derives the residual lower bound from the
  stated linear term plus quadratic remainder; and proves that the resulting
  actual tube budget is bounded by the coupled cost
  `overlap_i * tangential_i / a_i * (rho_i^{-1} + 2(L_i+1)/a_i)`.
  `P1TwoScalePosteriorAssembly.lean` then uses precisely this effective atlas
  for the allocated-tail theorem.  Thus a caller cannot reuse a raw-window
  summability certificate after nonlinear control shrinks the window.  This
  closes the codimension-one local-to-countable budget plumbing only; it is
  not a nonlinear high-codimension normal-bundle/coarea theorem and does not
  derive an atlas or a near-level complement from the P1 hypotheses.
- The codimension ladder now has a third independent normal direction:
  `P1ThreeNormalGaussianMass.lean` proves from an **actual nonlinear residual
  energy inequality** the
  `epsilon^3/(a_1 a_2 a_3)` mass scale by explicit three-fold Fubini, while
  `P1FourVariableThreeNormalTube.lean` combines it with a literal four-
  dimensional square-chart change of variables and the full chart determinant.
  This is useful negative discipline as well as positive progress: the
  smallest normal scales, residual energy, and ambient determinant remain
  separate quantities.  It raises the verified local model from two to three
  normal coordinates, but it is still a finite product-coordinate theorem;
  arbitrary finite rank, normal-frame construction, and the nonlinear coarea
  relation to `sqrt(det(A^* A))` remain unproved.
- `P1FiniteNormalGaussianMass.lean`, `P1FiniteNormalQuadraticEnvelope.lean`,
  `P1FiniteNormalAnisotropicQuadraticEnvelope.lean`, and
  `P1FiniteNormalTube.lean` now replace that finite ladder by an **arbitrary
  finite-rank local theorem**.  Starting from an actual nonlinear residual,
  actual square-chart COV, an anisotropic linear normal lower bound, and a
  quadratic remainder, Lean proves the chart-image mass bound with the exact
  factor `prod_i epsilon/a_i`.  The nonlinear window is paid by a positive
  lower scale `aFloor`, but the final mass retains every `a_i`; hence the
  local proof does not collapse the normal Gram product to `aFloor^q`.
  This is still conditional local analysis, not a coarea theorem: it neither
  constructs a measurable normal frame from a general derivative nor proves
  that its `a_i` are the singular values whose product is
  `sqrt(det(A^* A))`; nor does it construct/sum a global nonproper atlas.
  `P1RectangularNormalGram.normalGramFactor_eq_prod_normalSingularScale`
  makes that remaining identification explicit: only the derivative's
  ordered singular-scale list has the proved Gram-product equality.
- `P1CountableFiniteNormalTubeMass.lean` now supplies the matching **fixed
  finite-rank countable bridge**.  Its one common positive-noise ambient
  likelihood is explicitly shared by all charts; least-index allocation is
  therefore a genuine disjoint cover of the same density, rather than a
  collection of chart-specific proxies.  From actual COV/residual fields it
  derives an epsilon-uniform bound for each allocated chart after division by
  the literal normal noise product, with the displayed scale-free budget
  `tangential integral * prod_i(2 sqrt(2 pi)/a_i)`, and then reassembles the
  measurable overlapping atlas into the covered global mass.  A quadratic
  refinement constructs the residual-energy field rather than assuming it.
  The still external step is to derive summability of that geometric budget,
  measurable normal charts, variable-rank stratification, and the posterior
  complement from the stated intrinsic hypotheses.
- `P1FiniteNormalTwoScaleAssembly.lean` carries this fixed-rank allocated
  tail into the existing (N)-then-(epsilon) numerator theorem.  Its
  conclusion is deliberately conditional on finite-head limits, literal
  complement decay, and exact full reassembly; only the adaptive-tail part is
  discharged from the common-density finite-normal geometry.  Thus the
  high-codimension path no longer silently falls back to a codimension-one
  tail theorem, but it still is not the full P1 posterior-law theorem.
- `P1FiniteNormalIntrinsicBudget.lean` removes one further artificial
  premise from that fixed-rank path.  A proper depth function, exponential
  decay of the **actual tangential integral**, and a lower bound for each
  normal scale formally imply summability of the displayed reciprocal-scale
  budget.  The corresponding two-scale theorem consumes this factorwise
  geometry directly.  This is a sufficient uniform regime, not the desired
  sharp nonuniform intrinsic criterion and not a derivation of those factors
  from an arbitrary clean fibre.
- `P1GeneralFiniteNormalTube.lean` removes the remaining artificial
  one-dimensional tangent restriction in the local result: for every finite
  tangential rank and every finite normal rank it proves actual square-chart
  COV plus the anisotropic quadratic-residual Gaussian bound.  This enlarges
  the proved **local** class to arbitrary finite ambient coordinate dimension;
  `P1CountableGeneralFiniteNormalTubeMass.lean`,
  `P1GeneralFiniteNormalIntrinsicBudget.lean`, and
  `P1GeneralFiniteNormalTwoScaleAssembly.lean` now lift this result through a
  countable common-density atlas, factorwise Gaussian/exponential geometry,
  canonical overlap allocation, and the (N)-then-(epsilon) tail theorem
  for arbitrary fixed finite tangent and normal ranks.  The spectral regime
  now also allows nonuniform individual normal scales and controls the actual
  tangential integral relative to their product; this is the exact form that
  becomes a `pi/J` condition once a normal-frame/Gram identification exists.
  `normalGramFactor_eq_prod_coordinateScales_of_eq_normalSingularScale` now
  proves that interface exactly for any certified singular-scale coordinate
  list.  It still does not construct a measurable normal frame or nonlinear
  coarea bridge, establish sharpness of the spectral criterion, or prove the
  countable **variable-rank** global theorem.
- `P1GeneralFiniteNormalUniformTightness.lean` makes the preceding tail
  statement uniform in positive noise: both the factorwise and spectral
  intrinsic regimes imply an allocated-atlas `N`-then-`epsilon` tail that is
  uniformly small after a finite head.  The public result does not take a
  `Summable` sequence as input; that series is derived internally from the
  displayed Gaussian geometry.  It cannot by itself bound a literal ambient
  complement, because the current local atlas data carry neither a global
  residual energy/prior nor a low-sublevel coverage theorem.  That omission
  is now explicit rather than hidden inside an unproved `complement` field.
- `P1EnergyGapComplement.lean` adds the analytic half of a literal global
  complement argument: a proved energy gap \(\delta>0\) makes its Gaussian
  likelihood negligible even after division by any fixed finite normal power.
  It deliberately assumes neither a chart cover nor a posterior denominator;
  an application must still derive the actual low-sublevel coverage, prior
  control, and gap from its nonlinear map.
- `P1EnergyGapPosteriorTail.lean` promotes that pointwise analytic fact to a
  true posterior statement under a probability prior: a measurable region
  with a proved energy gap and an independently proved evidence floor has
  normalized mass tending to zero at any fixed finite codimension scaling.
  It is intentionally not an adapter for the current Lebesgue-density
  witnesses; those must first construct their Gaussian prior measure and
  derive the low-sublevel coverage/gap from the map.
- `P1EnergyGapGaussianPriorBridge.lean` now performs that measure-theoretic
  conversion for the mixed polynomial witness, using the certified affine
  Gaussian pushforward and `withDensity` integration rather than asserting a
  density equivalence.  It identifies the standard-Gaussian evidence and
  event posterior exactly with the witness's normalized Lebesgue-density
  posterior, and applies the actual `9/16` outside-window energy gap.  This
  completes this bridge for the witness only; it is not a generic coarea
  argument.
- `P1ActualEnergyAtlasReassembly.lean` supplies the global Lean-local
  reassembly that was previously only an interface: for a literal measurable
  atlas, least-index allocated cells partition its union, and a proved
  low-energy coverage implication yields the actual residual-energy barrier
  on the literal outside.  Under a probability prior it exactly decomposes
  the full evidence into the allocated series plus that outside integral, and
  derives its rescaled/outside posterior decay.  It has no `Summable` or
  `complementMass` premise and specializes to the existing finite-normal
  chart images.  Producing those chart images, coverage, density transport,
  and evidence floor from an arbitrary nonlinear map remains separate work.
- `P1IntrinsicEnergyAtlasCertificate.lean` makes this reassembly executable
  from one named geometry certificate: literal charts and normal windows,
  prior-weighted spectral volume decay, measurable images, and a low-energy
  cover derive the allocated-atlas uniform tail, literal complement decay,
  and evidence split without a `Summable` or complement-mass field.
  `P1DerivativeLinkedEnergyAtlasCertificate.lean` then prevents a free scale
  list from being relabelled as geometry: at real submersion basepoints of
  `F : R^d -> R^m`, it derives the chart scale product from ordered singular
  scales as `sqrt(det(DF DF*))`.  These certificates do not construct the
  required atlas for arbitrary `F`, or supply nonlinear coarea.
- `P1PlanarScalarNormalFrame.lean` closes a narrow but genuine geometric
  subcase of the missing frame bridge.  For an arbitrary `C¹` scalar
  submersion on `R²`, it derives the Riesz unit normal directly from `Df`,
  proves continuity/measurability, identifies the positive codimension-one
  Gram factor with the normal scale, and obtains Mathlib's local residual ×
  tangent product chart.  This is not a high-codimension measurable-frame or
  nonlinear coarea theorem, and it supplies no countable-atlas/remainder law.
- `P1FiniteDimensionalSubmersionNormal.lean` extends the intrinsic
  derivative-level construction to every finite-dimensional real `C¹`
  submersion `F : R^d -> R^m`: it proves
  \(N_x=(\ker DF(x))^\perp=\operatorname{range}DF(x)^*\), constructs the
  actual restriction \(DF(x)|_{N_x}\), proves its injectivity and, under the
  submersion condition, surjectivity, and identifies its positive normal Gram
  square as `det((DF|N)* (DF|N))`.  The implicit-function chart has the
  original nonlinear residual as its first coordinate.  It remains pointwise
  and local: a varying measurable orthonormal frame, compatible countable
  atlas, nonlinear Hausdorff/coarea disintegration, and fibrewise posterior
  law are still open O2 work.
- `P1FiniteOutputNormalGram.lean` fixes the coefficient for arbitrary finite
  output dimension: the frame-free residual normal Jacobian is
  `J_perp(DF)=normDet((DF)*)`, with `J_perp(DF)^2 = det(DF (DF)*)`.  At a
  submersion it is positive and coupled to the actual implicit local product
  chart.  This rules out replacing it by an ambient determinant which would
  vanish when `DF` has a kernel.  It remains a local differential/Jacobian
  result, not a nonlinear coarea or fibre-disintegration theorem; see
  `O2ArbitraryFiniteOutputNormalGramBoundary.md`.
- `P1LocalNormalChartCoV.lean` goes one step further locally: it ambientizes
  the strict-IFT product chart, proves source injectivity and residual
  recovery, and applies the verified square-chart COV formula.  When a chart
  derivative factorization is actually supplied, the formula is rewritten
  with the derived `sqrt(det(DF DF*))` factor.  The implicit-chart API does
  not itself export that derivative factorization, and no nonlinear
  Hausdorff/coarea disintegration is claimed; see
  `O2LocalNormalChartCoVBoundary.md`.
- `P1MeasurableNormalCoordinates.lean` removes the remaining hidden-frame
  assumption at the coordinate-basis level: the actual field
  \(x\mapsto DF(x)^*\) is continuous, its images of the fixed residual
  Euclidean basis are jointly Borel measurable, span exactly
  \((\ker DF(x))^\perp\), and are linearly independent at a submersion.
  These are measurable normal coordinates, not an orthonormal frame; Borel
  Gram inverse-square-root/QR normalization, compatible tubes, and coarea
  still require separate proof.
- `P1BorelOrthonormalNormalFrame.lean` closes that normalization step in the
  first nontrivial fixed-rank case: for a `C¹` map `R^d -> R²`, it derives
  positive definiteness of `DF DF*` from actual submersivity, expands a
  total two-step Gram--Schmidt construction into Borel operations, and proves
  that on the submersion locus the resulting frame is orthonormal and spans
  exactly `(ker DF)⊥`.  This is not yet the requested arbitrary-`m` measurable
  frame theorem, nor a nonlinear normal-bundle/coarea disintegration; the
  precise boundary is recorded in `O2BorelOrthonormalNormalFrameBoundary.md`.
- `P1GeneralBorelOrthonormalNormalFrame.lean` now extends that frame theorem
  to every fixed finite target dimension `m`.  Strong induction expands the
  finite Gram--Schmidt recursion into Borel operations, so the total frame is
  globally Borel and becomes an orthonormal frame of `(ker DF)⊥` at every
  true submersion point—without a QR/Cholesky selector or pivot assumption.
  This completes O2's measurable-frame selection layer.  It does not provide
  a continuously trivialized bundle, compatible normal tubes, or nonlinear
  coarea/disintegration; those remain separate O2 obligations as stated in
  `O2GeneralBorelOrthonormalNormalFrameBoundary.md`.
- `P1MixedCodimensionPolynomialWitness.lean` now records a real nonlinear
  mixed-rank test map rather than a formal list of codimension weights:
  `F(x,y) = (x*y, y*(y-1))` has exactly the noncompact sheet
  `{(s,0)}` and the isolated point `(0,1)` in one zero fibre.  Lean verifies
  the actual derivative factorization on the sheet, the identity derivative
  at the isolated branch, their exact quadratic normal forms, and true local
  residual-energy bounds.  Consequently its literal Gaussian likelihood has
  a derived `O(epsilon)` sheet normal-mass bound and an `O(epsilon^2)`
  isolated normal-mass bound; the latter is transported by a verified local
  change-of-variables formula to the ambient polynomial likelihood rather
  than left as a coordinate calculation.  Lean also proves that the literal
  low-energy set is covered by those two actual tubes, with a `9/16` energy
  gap outside them, and that the Gaussian-prior-weighted likelihood has
  finite positive evidence and a normalized density of integral one.  More
  strongly, the same **actual** posterior has an evidence lower bound
  `Omega(epsilon)` from a positive-area sheet box, while its literal isolated
  normal-tube numerator is `O(epsilon^2)`.  Therefore
  `mixedPosteriorWeight_isolatedNormalTube_mass_tendsto_zero` proves that the
  isolated codimension-two tube has normalized posterior mass `O(epsilon)`
  and tends to zero.  Separately, the literal ambient complement
  `y <= -1/2 or 3/2 <= y` has a certified `9/16` residual-energy barrier;
  its normalized posterior mass is bounded by a Gaussian
  `epsilon^(-1) exp(-9/(32 epsilon^2))` tail and tends to zero.  This is
  evidence that the variable-rank gap is geometric rather than a bookkeeping
  convention.  The coordinate image is exactly the literal ambient isolated
  strip, and its overlap with the outside set is removed before integration;
  Lean therefore proves that the complete normalized posterior mass of
  `sheetHalfTubeᶜ` tends to zero.  This is a genuine global fixed-tube
  concentration result for this nonlinear mixed-codimension posterior.  It
  is *not* a coarea theorem or a sharpness theorem for the proposed spectral
  condition. The rescaled posterior-law refinement for this one witness is
  recorded separately below; it does not promote the construction to an
  arbitrary-fibre theorem.
- `P1MixedCodimensionPosteriorLaw.lean` strengthens the same variable-rank
  witness from fixed half-tube concentration to a real projected posterior
  law: for every fixed positive normal width the true normalized posterior
  mass outside the sheet tube vanishes, and every bounded continuous test of
  the normal coordinate converges to its value at zero.  The proof controls
  the literal normal band, the pre-existing tube complement, and their union
  against one posterior density.  It is deliberately only the normal
  projection's Dirac law—not the rescaled tangential law or a full ambient
  posterior weak limit.
- `P1MixedCodimensionRescaledSheet.lean` adds the exact sheet chart
  `(s,u) ↦ (s, epsilon*u)` for that same posterior.  It proves the literal
  `epsilon` Jacobian identity, the rescaled nonlinear kernel and its
  `s`-dependent limiting density, and derives its integrable Gaussian
  majorant from the physical half-tube rather than assuming a summable
  envelope.  It also proves the rescaled mass of the sheet-half-tube
  complement vanishes, normalizes the limiting density into an explicit
  probability measure, and proves the actual ambient posterior's
  *tangential marginal* converges against every bounded continuous test
  (hence every bounded-Lipschitz test).  This is a real selected-branch law
  after literal complement reassembly.
- `P1MixedCodimensionFullRescaledLaw.lean` closes the remaining explicit
  witness reassembly: for every bounded continuous test of **both** rescaled
  coordinates it transports the physical sheet tube by the exact
  `(s,u) ↦ (s,epsilon*u)` COV identity, and sends the literal isolated/exterior
  complement to a declared cemetery point. The complement has vanishing true
  posterior mass, so the resulting total collapsed-rescaling functional
  converges to the named two-dimensional `sheetRescaledLimitMeasure`; this
  includes the bounded-Lipschitz class. It is not a total-variation claim and
  it does not create a general measurable variable-rank coarea
  disintegration. Its value is to remove the former tube-union/law gap from
  the actual mixed polynomial example.
- `P1RadialFixedAtlasLikelihoodEnvelope.lean` applies that atom to the
  **actual nonlinear radial midpoint map** on the noise-independent fixed
  atlas.  Its certified normal scale is `a_n = pi r_n^2 / 2`, its remainder
  field is the geometric `L_n = 200 r_n^3`, and the chart window is the
  literal minimum of the fixed-annulus radius and `a_n / (2(L_n + 1))`.
  Lean proves the residual lower bound and the Gaussian-likelihood envelope
  for the nonlinear map itself, rather than a surrogate linear residual.
  It also proves continuity of the explicit residual curve and integrates the
  actual likelihood over the full fixed normal window against the exact
  Gaussian mass, with the certified explicit factor
  `2 sqrt(2 pi) epsilon / a_n`.  This is a local normal-coordinate integration result; it
  does not perform a two-variable tube/Jacobian change of variables or
  establish the arbitrary-fibre theorem.
- The same fixed-atlas module now recovers the **full source Gaussian tail**
  on its literal window: the exact polar source factor is bounded by a
  universal constant times `r_n exp(-r_n^2/2)`, rather than the
  `exp(-r_n^2/8)` tail used by the earlier wide adaptive tube.  The same file
  now proves the actual contracted-centre residual inequality with the
  explicit loss `epsilon^2 * 17 r_n / 32`, derives its nonlinear normal-mass
  bound, multiplies it by that exact source/Jacobian factor, and proves the
  resulting branch budgets summable against the literal `q=0` fixed-atlas
  Gaussian tail.  This closes the previously missing *local*
  positive-refresh bridge without reusing the wider adaptive majorant.
  It also proves why the general theorem still needs a two-scale argument:
  the retained loss is branch dependent before division by the normal scale,
  so it cannot be erased by a claim of uniform fixed-atlas coercivity.
- `P1GaussianNormalProfile.lean` makes the next analytic boundary explicit:
  the normalized one-dimensional profile
  `sqrt(b/pi) exp(-b u^2)` has Lean-checked mass exactly one for `b > 0`.
  A verified pointwise chart estimate by this profile and the intrinsic
  Gaussian tube budget now yields the integrated chart-mass inequality by a
  reusable theorem.  A general chart must still supply its measurable
  coordinate map and Jacobian estimate; those are intentionally not encoded
  as an automatic consequence of local smoothness.
- `P1TwoVariableTubeJacobian.lean` turns the relevant standard analytic
  bridge into a trusted reusable lemma: for a real two-dimensional chart with
  an actual Fréchet derivative and proved global bijectivity, ambient
  integrals and integrability are exactly equivalent to their chart forms
  with the pointwise factor `|det D chart|`. Its local measurable/injective
  version is the form needed for a countable tube atlas. It neither supplies
  such a chart from clean-fibre hypotheses nor bounds its determinant; those
  are still the mathematical content required for P1 rather than an assumed
  interface.
- `P1FiniteDimensionalTubeJacobian.lean` now makes that COV bridge genuinely
  finite-dimensional rather than silently tied to `ℝ × ℝ`, and the planar
  bridge delegates its local COV/integrability claims to it.  In parallel,
  `P1TwoNormalGaussianMass.lean` proves a separate two-normal product result:
  an actual anisotropic squared-residual lower bound yields the exact
  `epsilon^2/(a_1 a_2)` Gaussian window budget by Fubini.  These modules make
  the codimension scaling explicit.  `P1RectangularNormalGram.lean` now
  supplies the exact missing *linear* rectangular factor:
  `normalGramFactor A = sqrt(det(A^* A))`, its square identity, strict
  positivity under injectivity, its singular-value product, and the exact
  linear Euclidean-Hausdorff area formula.  The still-open P1 geometry is therefore the nonlinear
  normal-bundle/coarea construction that connects this factor to tube measure,
  not a missing determinant wrapper.
- `P1ThreeVariableTwoNormalTube.lean` composes those two trusted layers on a
  literal one-tangent/two-normal chart.  Given an actual Fréchet derivative,
  an injective measurable chart, a true anisotropic squared-residual lower
  bound, and an integrable tangential weight, it proves the ambient tube bound
  with the exact product normal factor
  `epsilon^2/(a_1 a_2)` (including the full square-chart determinant).  Thus
  the codimension-two result is an actual COV-to-mass theorem, not two unused
  helper lemmas.  It still does not claim that an arbitrary `F : R^d -> R^m`
  supplies those hypotheses automatically.
- `P1ParabolicTubeChart.lean` is the first **genuinely non-radial nonlinear
  check** on this architecture: for `F(x,y)=y-x^2`, Lean verifies a global
  parabolic tangent--normal chart, its actual Fréchet derivative with
  determinant `J=1`, its exact near-level coverage and normal residual, and
  integrability of the actual tangential--normal Gaussian product.  Its
  skew-product proof now also establishes exact preservation of ambient
  Lebesgue volume, exact change of variables for every integrable observable,
  transport of the coordinate product to the true ambient nonlinear
  likelihood, and exact normal mass `sqrt(2 pi) * epsilon`.  It shows that
  the local normal/Jacobian accounting is not an artefact of circular
  symmetry.  It is only a `J=1` instance: it does not yet prove a
  measure-pushforward formula with variable `J`, or derive a variable `pi/J`
  field from intrinsic hypotheses.
- `P1VariableJacobianTubeChart.lean` adds a nonconstant-`J` nonlinear check:
  `F(x,y)=exp(-x)y` has a global chart
  `(s,v) -> (s, exp(s)v)`, determinant `exp(s)`, and exact normal derivative
  `exp(-s)`. Lean proves that the reciprocal normal scale is the chart
  determinant, that the literal unnormalized Gaussian `pi/J` coefficient on
  the noncompact fibre is a translated integrable Gaussian, and that the
  complete ambient Gaussian-prior/Gaussian-likelihood is integrable through
  the exact local/global Jacobian transport.  Its complete ambient integral
  is now bounded by the literal fibre integral `integral pi/J` times the
  exact normal mass `sqrt(2 pi) epsilon`, with product Fubini and the actual
  Jacobian retained throughout.  `P1OneDimensionalNormalMass.lean` further
  makes the nonlinear normal step reusable: a true residual lower bound, or
  a proved linear scale plus quadratic remainder, yields the same explicit
  full-window mass bound.  These are analytic bridges, not a derivation for
  arbitrary countably many strata.
- `P1TwoVariableTubeNormalEnvelope.lean` now closes the corresponding
  **one-chart analytic assembly**: actual local Fréchet change of variables,
  a true nonlinear residual lower bound, and an integrable tangential weight
  yield an ambient tube-mass bound with the exact
  `2 sqrt(2 pi) epsilon / a` normal factor.  The variable-J model applies the
  theorem on every fixed normal window, so the local theorem is not an unused
  abstract interface.  What remains open is precisely the nonlocal part of
  P1: deriving a countable measurable atlas, its tangential bounds and its
  summability from the displayed intrinsic hypotheses.  Its second theorem
  expresses the result directly as `epsilon` times the existing
  `gaussianTubeBudget`: the only remaining input is an explicit bound on the
  *actual* tangential mass by the radius/overlap/weighted-volume factors.
- `P1RadialLimitingMeasure.lean` now constructs the radial witness's
  **literal ambient probability measure**, not merely its test functional:
  normalized angular Lebesgue measure is pushed forward by every actual
  caustic-circle coordinate map and mixed using the source-derived physical
  circle coefficients.  Lean proves unit mass, identifies its integral
  against every bounded continuous planar test with the already-derived
  normalized series, and hence upgrades the existing posterior quotient
  theorem to convergence against this explicit measure.  This closes the
  witness-level measure-representation gap only; it does not prove the
  proposed general intrinsic posterior-law theorem.
- `P1EscapingTubeComplexity.lean` now uses the **same factorwise budget
  language** on the negative side.  Its exact escaping Gaussian density over
  exact root slope is provably non-summable; moreover any geometry whose
  radius, normal lower bound, tangential factor and overlap are no more
  favourable than those physical zero-dimensional branch data has a
  non-summable `GaussianTubeGeometry` budget.  This is an obstruction theorem
  for the common complexity mechanism, while remaining explicit that it is
  not itself a global-tube-atlas construction.
- The same escaping module now proves the stronger displayed-condition
  obstruction: for every exponent `q`, every positive fixed chart-radius
  sequence, every nonnegative local remainder field, and every cover
  multiplicity at least one, the zero-dimensional specialization of the
  displayed `G_q` has divergent series.  The reason is intrinsic—the exact
  Gaussian prior divided by the exact root slope is already non-summable—and
  not a choice of an unfavourable auxiliary tube geometry.
- `P1EscapingPosteriorCounterexample.lean` certifies the smooth candidate
  forward map, its integer fibre atoms, their derivatives, and the divergence
  of the formal local coefficient sequence. `P1CompactGeometry.lean` and
  `P1EscapingPosteriorNonTightness.lean` additionally prove the finite
  compact numerator bound and that every compact set has normalized posterior
  mass tending to zero along the explicit positive-noise sequence.
- `P1EscapingPosteriorMeasureTightness.lean` upgrades that real-mass statement
  to the actual normalized `withDensity` posterior family: every positive-noise
  member is a probability measure, its values on measurable events agree with
  the previously defined posterior masses, and the explicit positive-noise
  subsequence is not tight in `IsTightMeasureSet`'s standard sense. This is a
  sharpness witness for the need for a global tightness mechanism, **not** a
  proof that the displayed `G_q` condition is necessary or sufficient in full
  generality.
- `P1RadialComplexityDichotomy.lean` now records the resulting **realised
  witness-level dichotomy** in one place. Its positive side joins the literal
  `pi/J` radial coefficient, fixed-atlas displayed-complexity tail, and full
  ambient posterior weak limit; its negative side joins the unavoidable zero-dimensional
  displayed-complexity divergence to actual compact-mass escape. This is
  evidence that the candidate's global-tightness requirement is mathematically
  discriminating, but it is deliberately not stated as a general equivalence
  or as the unproved P1 theorem. See `P1_RADIALLY_REALISED_DICHOTOMY.md`.
- `P1CountablePlanarTubeMass.lean` now supplies the missing **actual-atlas
  global mass bridge**. Its hypotheses expose literal planar chart maps,
  Fréchet derivatives, **noise-indexed** ambient likelihoods, tangential weights, residuals,
  measurable **chart-specific tangential domains**, and normal-window bounds.
  The density is explicitly indexed by `epsilon`, so the theorem models a
  genuine positive-refresh posterior rather than a fixed density with an
  artificially shrinking bound. (The tangential domain is not hard-coded as `univ`, which would invalidate
  polar/fundamental angular charts by destroying injectivity.) From actual COV
  and `GaussianTubeGeometry` it
  derives summability of true chart-image masses. For a measurable atlas
  with overlap, it assigns every point to its least-indexed chart, proves
  that these allocated pieces are disjoint with exactly the original union,
  and bounds the covered global density by the intrinsic budget. Its
  `rescaledTubeMass` statements divide by the natural one-normal
  `epsilon` scale and give an epsilon-independent summable majorant, so this
  is a uniform tightness input rather than a frozen-noise summability fact.
  The same module bounds every `i >= N` rescaled real-mass tail by the
  intrinsic budget tail and proves that tail vanishes as `N -> infinity`.
  The same conclusion holds for the least-index **allocated** (hence globally
  non-overcounted) masses;
  this gives the required `N`-then-`epsilon` order without exchanging limits.
  No chart-envelope sequence and no disjoint-atlas fiction is assumed. The
  remaining arbitrary-fibre step is to derive this data, the near-level
  complement estimate, and quantitative local asymptotics from items 1--3.
- `P1ActualPosteriorAssembly.lean` keeps the final two-scale probability
  algebra separate from those analytic inputs.  It proves that a literal full
  rescaled numerator converges only after it is explicitly reassembled as a
  countable chart series plus a vanishing complement; an independently
  calibrated, nonzero full denominator is then used for the quotient.  It
  also gives the explicit quotient-error penalty once that denominator stays
  above half its limiting value, and an exact finite-head/shifted-tail/full-
  complement identity. This
  does not discharge the still-open chart construction or complement decay,
  but prevents a later proof from normalizing a selected tube proxy as if it
  were the full posterior.
- The same assembly module now has a **real scalar-to-observable transfer**
  for both real and Banach-valued bounded tests.  Given a literal moving
  complement, a nonnegative actual density and its scalar complement mass,
  it proves the corresponding Bochner test integral vanishes.  This is not a
  claimed vector estimate from scalar algebra: the proof uses the norm of the
  real density-times-test integrand and Bochner integrability.  Therefore an
  eventual P1 Banach-observable theorem has a checked complement-transfer
  step once its scalar near-level mass is established.
- `P1TwoScalePosteriorAssembly.lean` proves the actual `N`-then-`epsilon`
  convergence mechanism: a fixed head may converge branchwise for each
  chosen finite `N`, while a nonnegative adaptive tail has one uniform budget
  tending to zero and the true complement decays uniformly in `N`.  Its
  conclusion is full-numerator convergence.  The allocated-tail bound has
  the required form and is packaged as an actual tail/budget pair; deriving the uniform complement hypothesis from general
  near-level geometry remains open.
  `twoScaleNumerator_tendsto_of_allocatedTail` plugs that pair directly into
  the two-scale theorem from a noise-indexed coordinate likelihood bound, so
  no overlapping-chart tail is passed to the final posterior step.
  Its `twoScaleBanachNumerator_tendsto` counterpart now gives the same
  `N`-then-`epsilon` theorem for normed observables: unlike the scalar tail,
  the test-weighted adaptive tail is controlled in norm by the scalar budget.
  `twoScaleBanachPosteriorObservable_tendsto` then performs only the legal
  real-denominator scalar action.  This is the required analytic form for a
  Banach-observable extension, but still awaits an arbitrary-fibre finite-head
  asymptotic and true complement estimate.
- `P1RadialTwoScaleComplement.lean` now connects the **actual radial
  residual-gap estimate** to that two-scale interface.  On the genuine
  high-energy source complement, the existing widening gives a lower bound
  of order `epsilon * sqrt(-log epsilon)` for the true contracted residual;
  the exact rescaled Gaussian kernel is therefore bounded by
  `(2 / pi) * epsilon`, and integration uses the real probability mass of
  the standard-Gaussian source measure.  Lean records the resulting
  head-uniform `O(epsilon)` complement condition, rather than adding it as a
  tail assumption.  This validates the residual-gap half of the two-scale
  argument for the radial witness only.  It does **not** construct the
  required arbitrary-fibre near-level cover or turn that witness estimate
  into the displayed P1 theorem.

This is not the displayed theorem.  The radial witness now has a full
adaptive-tube pointwise normal envelope, a fixed-atlas
radius/overlap/near-level substructure, and an explicit polynomial remainder
field with a summable radial displayed tail, as well as a global source-space
posterior-law calculation.  The escaping witness violates the displayed
zero-dimensional complexity condition itself.  The unresolved analytic core
is still to integrate this pointwise bound through measurable tube charts and
derive the exact `pi/J` complexity from the Euclidean hypotheses in items 1--3
for an arbitrary nonlinear countably clean fibre.  Until those results are closed, the modules are a rigorous proof
architecture plus a fully proved radial witness and sharpness witness, not a
generic P1 theorem or a novelty claim.
