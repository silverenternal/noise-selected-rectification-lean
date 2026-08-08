# OU-Rectification Selection Blueprint

This blueprint follows the proof-engineering discipline used by the PFR Lean
project: theorem statements have stable names, dependencies are explicit,
formal tasks are atomic, and `proposed`, `refuted`, `restricted`, and `proved`
nodes are never conflated.  The blueprint is a map of proof obligations, not a
substitute for mathematical novelty or peer review.

## Independent claim under test

Let `gamma_d` be standard Gaussian measure and `nu` a regular target.  On the
fixed-pushforward fibre

```text
M(gamma_d,nu) = {T : T_# gamma_d = nu},
```

OU-refresh the source in the coupling `(X,T(X))`, exactly rectify the refreshed
coupling, and call the endpoint map `V_c(T)`.  The candidate new object is the
one-sided generator

```text
A(T) = lim_{c -> 0+} (V_c(T)-T)/c.
```

The programme asks whether `A` is a well-posed, strictly selecting flow toward
the Brenier factor and whether the discrete recurrence has a sharp accumulated-
viscosity threshold.  It does **not** claim that ordinary rectification, polar
factorization, or constrained transport-cost descent is new.

The current bridge conjecture is sharper: at the Brenier factor, the Frechet
linearization of the OU-rectification generator on the Gaussian
measure-preserving tangent sector is `-Delta_1/6`, where `Delta_1` is the
classical Gaussian Hodge-Kodaira Laplacian on one-forms. The Hodge operator and
its spectrum are prior theory; only their derivation from exact rectification,
the nonlinear extension on the polar fibre, and the sharp discrete selection
law can be contributions.

## Long-horizon Flow Theory

The OU programme is the first chart of a broader but precisely delimited
theory. Given a reference measure `mu`, a `mu`-invariant reversible semigroup
`P_h`, a target `nu`, and a law-defined rectification map `R`, define on the
fixed-pushforward fibre

```text
V_h = R after source perturbation by P_h,
A   = graph-limit_(h downarrow 0) (V_h-Id)/h.
```

“Flow Theory” asks for the full implication chain

```text
(mu,P_h,R) -> closed generator A -> nonlinear flow S_tau
             -> polar equilibrium/obstruction
             -> sharp nonstationary product law for V_(h_k).
```

There are three admissible outcomes at the operator-identity node:

1. `A` is the intrinsic vertical gradient of transport energy;
2. `A` has a canonical gradient + skew + null decomposition, leading to a
   hypocoercive rather than pure-gradient theory;
3. the difference quotients do not close on the proposed domain, in which case
   the maximal domain and the certified obstruction become the theorem.

The abstract theory may only be generalized from a proved OU node. No Lean
structure is allowed to contain “generator exists”, “Brenier is the unique
zero”, or “the flow converges” as a field used to recover the same conclusion.
The master F0--F7 ladder and completion gate are in the Lean project root
`todo.json`; P0--P5 below remain the concrete OU proving ground.

## Prior-theory collision gate

The following theories must be compared at operator level, not by title or
abstract:

- Brenier polar factorization identifies the target selector.
- Angenent--Haker--Tannenbaum (AHT) already defines a constrained minimizing
  flow for Monge transport.
- Modin's vertical gradient flow places transport-cost descent on a fixed
  pushforward fibre; the Gaussian restriction connects to matrix polar flows.
- Fibered-Wasserstein entropic relaxations of AHT already have weak-solution and
  long-time convergence theorems.
- Hertrich--Chambolle--Delon define the identical smoothed-rectification update
  and leave convergence to optimal transport open.
- Tikhonov, Sinkhorn, and Schrödinger theories already contain several
  vanishing-regularization selection principles.

If the computed generator is exactly an existing flow after a constant time
change, the main novelty claim is retired.  A state-dependent metric identity
is potentially useful but is not automatically a major theorem; it must yield
new well-posedness, rigidity, or sharp discrete consequences.

## Dependency graph

```text
OUV-0 exact definition and well-posedness boundary [written]
  |
  +--> OUV-1 planar derivative and strict energy dissipation [Lean proved]
  |
  +--> OUV-2 exact fixed classes
  |      +--> one-dimensional order-preserving case [flow orientation and CDF
  |      |    uniqueness Lean proved at explicit ODE well-posedness boundary]
  |      +--> commuting Gaussian case [positive coordinate-scale uniqueness
  |      |    Lean proved; Gaussian ODE diagonalization is prior boundary]
  |      +--> nonlinear radial Gaussian fibre
  |             +--> LC0 explicit probability flow/global strong L2 equation
  |             |    [Lean complete, including uniqueness of primitives]
  |             +--> LC1 caustic nullity/exact rare-tail law [Lean complete]
  |             +--> LC2 injective core/relative inverse/change of variables/
  |             |    Jacobian denominator and full positive-noise posterior
  |             |    [Lean complete]
  |             |      +--> fixed-c terminal quotient at contracted centre
  |             |      |    [Lean complete]
  |             |      +--> fixed-preterminal source-integrated spatial
  |             |      |    moduli [Lean complete]
  |             |      +--> actual fixed-c characteristic and terminal tube
  |             |      |    [open]
  |             |      +--> fixed-t vanishing-refresh posterior limit [open]
  |             +--> LC3 conditional contraction and radial displacement tail
  |             |    [Lean complete]; true rectification velocity bridge [open]
  |             +--> LC4 explicit-flow weak continuity and abstract advected-
  |             |    velocity endpoint stability [Lean complete]; actual
  |             |    rectification weak endpoint/instantiation [open]
  |             +--> LC5 RLF promotion [open]
  |             +--> LC6 strict true rectification dissipation [open]
  |
  +--> OUV-3 first nonlinear coupled countertest [analytic inclusions open; fatal]
  |
  +--> OUV-4 operator identity against AHT/vertical flow [open; fatal]
         |
         +--> OUV-5 weighted-Hodge linearization near Brenier
         |      +--> LRH-1 conditional-density derivative [written; UGD open]
         |      +--> LRH-2 Gaussian Mehler regression [classical input]
         |      +--> LRH-3 weighted co-closed cancellation [written; domain open]
         |      +--> LRH-4 endpoint-ODE derivative [UGD/quotient and parameter
         |      |    differentiation open; moment-only route refuted]
         |      +--> LRH-5 finite multiplier and zero-noise spectrum
         |             [scalar ordering/rates Lean proved]
         |      +--> LRH-6 Sobolev closure [locked until LRH-1--4]
                |
                +--> OUV-6 local coercive selection theorem [locked]
                       |
                       +--> OUV-7 global flow and sharp annealing [locked]
                              |
                              +--> OUV-8 semigroup rigidity/universality [locked]
```

## Trusted boundary

- `GaussianAngle.lean` proves the exact planar angle update and finite-noise
  contraction.
- `GaussianScheduleSelection.lean` proves the finite-block nonsummable-noise
  selector; `GaussianSummableObstruction.lean` proves a finite-mass obstruction.
- `GaussianPosteriorPolarSelection.lean` connects that recurrence back to the
  genuine conditional-velocity matrix ODE and the actual Gaussian quadratic
  transport integral. Every `0<c<1` endpoint remains a non-potential rotation,
  every step strictly decreases the integral cost, and persistent refresh makes
  the true endpoint matrices converge to the unique potential rotation on the
  principal arc. Full refresh `c=1` is the exact one-step reset exception. This
  is a finite-dimensional polar-selection witness, not the nonlinear fibre
  theorem.
- `GaussianViscosityGenerator.lean` proves the exact zero-noise angular
  derivative, positivity of its rate, and strict infinitesimal decrease of the
  planar quadratic transport gap. It also proves an exact positive
  state-dependent metric representation of this flow as gradient descent of
  that gap. Consequently, the planar rate mismatch rules out only a constant
  time rescaling of AHT and supplies no standalone novelty claim.
- `GaussianLinearSkewMultiplier.lean` proves that the exact derivative of the
  planar angle map at the Brenier angle is
  `r arccos(r)/sqrt(1-r^2)` and lies strictly between zero and one for
  `0<r<1`.
- `GaussianFirstHermiteHodge.lean` proves in arbitrary finite dimension that
  the candidate first-Hermite update fixes the symmetric/gradient component
  and contracts the skew/rearrangement component by that multiplier. The
  analytic identification with the full map derivative remains open.
- `BrenierStationarity.lean` proves that two strictly increasing scalar
  transports with the same pushforward coincide when the target CDF is
  strictly increasing. It also proves orientation preservation for a continuous
  injective homotopy from the identity and coordinate-scale uniqueness after
  simultaneous Gaussian diagonalization. Applying these results requires the
  rectification ODE to meet the explicitly listed continuity/injectivity or
  diagonalization hypotheses.
- `WeightedHodgeStationarity.lean` proves the abstract closing lemma and its
  stable quantitative form: a generator lying in the target-gradient closure
  and annihilating that closure must vanish. It also proves that derivatives of
  locally constant smooth constraints annihilate curve velocities. The two
  OU-specific analytic inclusions remain open.
- `GaussianRadialTwist.lean` proves the nonlinear radial-twist group algebra.
  `GaussianRadialTwistDifferential.lean` closes the actual Frechet derivative,
  unit Jacobian, bijectivity, Lebesgue preservation, and radial-Gaussian
  measure preservation for the affine-profile family.
  `GaussianRadialTwistProbability.lean` identifies the normalized measure with
  the product of two standard real Gaussian probability laws. This is an inhabited
  nonlinear classical fibre. `GaussianRadialTwistFlow.lean` then constructs
  the actual one-parameter group, proves its all-time pointwise integral
  equation, proves the cubic velocity belongs to Gaussian `L²`, and uses a
  global secant bound plus dominated convergence to prove the genuine
  geometric trajectory has the claimed two-sided strong `L²` derivative.
  This bypasses rather than assumes the separate pointwise/Bochner Fubini
  interchange. `GaussianRadialTwistGlobalLpFlow.lean` then transports that
  tangent through the exact Koopman group and proves strong differentiability
  at every time.
  Equality of the centered geometric orbit, the `L²` Bochner primitive, and
  the pointwise-integral `L²` class then follows from uniqueness of globally
  differentiable primitives, closing the former representative/Fubini bridge
  without applying point evaluation to an `L²` class.
  `GaussianMomentClosure.lean` derives the actual one-dimensional and radial
  Gaussian moments from the exact MGF, including the integrals `16` and `768`.
  `RadialTwistDissipation.lean` certifies the candidate spectral scalar and
  cubic remainder-to-strictness gate; it does not identify the true generator.
  It also gives explicit distinct caustic points and proves midpoint
  noninjectivity and absence of a global left inverse for every nonzero
  amplitude. `RADIAL_TWIST_DISSIPATION.md` quantifies the remote Gaussian tail,
  so strict true dissipation requires
  a localized core/tail endpoint bridge; a global inverse-map argument is
  refuted.
- `RadialTwistCausticLaw.lean` proves the caustic circle is Gaussian null, the
  exact radial/core-tail probabilities, and their probability-valued
  beyond-all-orders decay. `RadialTwistCoreBounds.lean`,
  `RadialTwistCoreJacobian.lean`, and `RadialTwistCoreInjectivity.lean` prove
  the scalar budget, true Jacobian/determinant gate, and a product-norm global
  injective core with lower Lipschitz constant `1-18α`.
  `RadialTwistCoreInverse.lean` constructs the inverse only on the exact core
  image, with both relative composition identities and an explicit inverse
  Lipschitz bound. The global caustic remains; the next LC2 bridge is a
  posterior-density/heat-quotient estimate on that controlled image, without
  upgrading the relative inverse to whole-plane surjectivity.
  `RadialTwistCorePosteriorGate.lean` closes the restricted change-of-variables
  and positive Jacobian-denominator atom. `RadialTwistCorePushforward.lean`
  proves the exact restricted Gaussian RN density on the core image, with the
  inverse only measurable on that valid image. `RadialTwistCoreOverlap.lean`
  then proves that a positive-Gaussian-mass outside branch maps into this same
  image, while `RadialTwistFullPushforwardDecomposition.lean` retains the exact
  core-plus-outside measure under every positive-kernel transform.
  `PlanarMehlerKernel.lean` supplies the concrete positive kernels and honest
  bounded-set lower bounds. `RadialTwistOUContractedMap/Injectivity.lean`
  prove the true positive-noise centre, its derivative and sharp core
  lower-Lipschitz range. `RadialTwistPositiveNoisePosterior.lean` proves the
  exact contracted core/outside denominator split and fixed-parameter
  `0<D(z)<infinity`. `RadialTwistPositiveNoiseNumerator.lean` independently
  proves that the real vector numerator is Bochner integrable and splits
  exactly into core/outside terms at fixed parameters.
  `OUPosteriorBoundaryLayer.lean` then refutes a fixed-set endpoint-uniform
  lower bound and identifies the correct local scaling, while
  `RadialTwistOUCoreBoundaryLayer.lean` proves the normalized local response is
  uniformly bounded on `x=x0+(1-t)xi`.
  `RadialTwistCoreInteriorMargin.lean` removes the membership premise from
  that statement: an explicit squared-radius margin and the closed-form budget
  `(1-t)R <= min 1 (delta/(4||x0||+2))` place the entire nonempty measurable
  compact source chart inside the core and feed directly into the two-sided OU
  estimate. `TranslatedDilatedGaussianMass.lean` proves the missing planar
  Gaussian mass sandwich with constants independent of the endpoint gap.
  `RadialTwistLocalCorePosterior.lean` composes both results with the true
  kernel and proves exact cancellation of the singular kernel height against
  local area, yielding a nonsingular lower bound for the concrete core
  denominator. `RadialPosteriorBranchGate.lean` closes the actual midpoint
  point-branch likelihood test negatively, while `PosteriorSeparationGate.lean`
  states the correct conditional whole-outside bound.
  `RadialTwistTerminalOutsideTightness.lean` now splits the actual outside
  continuum into a compact annulus and an exact Gaussian tail, proves an
  attained terminal separation on the annulus, promotes it uniformly near
  `t=1`, and derives a concrete compact-plus-tail denominator bound.
  `RadialTwistGlobalTerminalSeparation.lean` then exploits exact Euclidean
  radius preservation to sharpen this to the whole outside continuum: its
  explicit radial gap is positive near `t=1`, giving direct separated-kernel
  control without a moving cutoff. The matching weighted numerator bound and
  the integrated quotient were the next gate. `PosteriorWeightedSeparationGate.lean`
  now absorbs the unbounded source coordinate with the true Gaussian first
  moment, and `RadialTwistGlobalOutsideNumerator.lean` proves that the complete
  outside Bochner numerator tends to zero at the contracted centre even after
  the explicit inverse endpoint factor.
  `RadialTwistLocalCoreNumerator.lean` closes the local Bochner-numerator half:
  it proves the scale-cancelled local integral, a finite local contribution
  velocity, and the exact decomposition of the full core numerator into this
  term plus a named nonlocal remainder.
  `GaussianFirstMomentAnnulus.lean` and
  `RadialTwistCoreAnnulusNumerator.lean` now close that nonlocal-core atom:
  the contracted lower-Lipschitz estimate turns the remainder into an explicit
  rescaled Gaussian first-moment tail, and a fixed inner denominator radius
  gives a relative bound without a spurious `1/(1-t)` loss.
  `TerminalTwoScaleSchedule.lean`, `VariableGaussianAnnulusSchedule.lean`, and
  `RadialTwistCoreAnnulusSchedule.lean` close the missing joint limit with
  `R(epsilon)=epsilon^(-1/2)`: the chart is eventually safe, the varying
  exponent has a fixed positive lower bound, the fixed-radius denominator
  inverse remains finite, and the normalized annular remainder tends to zero
  at the contracted centre. `RadialTwistCoreCenteredDecomposition.lean` then
  bridges the `ENNReal` and real local denominators and gives the exact
  local-plus-annulus centred identity. `RadialTwistFixedWindowPosteriorLimit`,
  `RadialTwistLinearizedOddCancellation`, and
  `RadialTwistFixedWindowNormalizedCenteredLimit` prove the fixed-window
  normalized defect tends to zero using a derivative bound generated from the
  actual `C¹` twist. `EpsilonRadiusGluing.lean` enforces the correct order of
  limits: choose a large fixed radius first, then send `epsilon` to zero.
  `RadialTwistCoreCenteredLimit.lean` consequently closes the complete core
  quotient. `RadialTwistGlobalOutsideCenteredDefect.lean` combines the outside
  numerator and mass before division, and
  `RadialTwistFullFixedCentreLimit.lean` proves the complete two-branch
  posterior velocity converges to the terminal base drift at the contracted
  centre. This is the project's complete exact fixed-centre quotient theorem; it is
  not an advected-characteristic or zero-refresh generator theorem. See
  `RADIAL_TWIST_FULL_FIXED_CENTRE_LIMIT.md`.
- `ConditionalExpectationTailContraction.lean` proves the generic Banach- and
  Hilbert-valued conditional `L²` contraction required by LC3.
  `RadialTwistTailVelocity.lean` specializes it to the radial Gaussian law,
  proves all-orders decay for both the unscaled displacement and the actual
  `kappa⁻¹`-normalized secant, before and after conditional expectation, and
  records pointwise convergence of the untruncated secant to the infinitesimal
  field. It also proves the exact third weighted Gaussian tail moment and uses
  it to close the moving-tail strong-`L²` error, before and after conditional
  expectation, to every algebraic order. No rectification-velocity identity,
  spatial derivative, ODE uniqueness, or regular-Lagrangian-flow stability
  follows from this explicit radial-family result.
- `PlanarEnergyNormBridge.lean` prevents a formalization mismatch from being
  hidden: the coordinate product norm and Euclidean transport energy are
  equivalent with explicit dimension-two constants but are not equal. Exact
  dissipation constants remain statements about `radiusSquared`.
- `HermiteHodgeSpectrum.lean` proves the candidate scalar damping law
  `lambda_n=(n+1)/6`, including its integral calculation and strict spectral
  ordering. Shigekawa's classical identity `Delta_1=L+Id` shows that this is
  exactly one sixth of the already-known Hodge-Kodaira spectrum; only the
  identification with the rectification derivative can be new.
- `HermiteFiniteNoiseOrdering.lean` proves an exact, non-asymptotic statement
  for the candidate derivative: at every interior interpolation time and after
  integration, each successive odd Hermite band has a strictly smaller
  multiplier. This remains conditional on LRH-1--4 identifying the scalar
  formula with the nonlinear rectification derivative.
- `HermiteFiniteNoiseBoundaryLayer.lean` proves the exact boundary coordinate,
  its Jacobian, the variance identity, the transformed pointwise kernel, the
  interval substitution, and recovery of the first-Hermite skew multiplier.
  `HermiteBoundaryLayerAsymptotic.lean` additionally proves the sharp
  fixed-refresh `k^(-1/2)` spectrum by dominated convergence, with every
  helper and main theorem checked against the trusted boundary.
  `HermiteCrossoverKernel.lean` proves the exact canonical
  `c_n=lambda/(n+1)` crossover from the moving kernel through the original
  odd-chaos multiplier. General sequential `k_j c_j -> lambda` stability
  remains open.
- `SpectralViscosityBudget.lean` inverts the candidate Hodge heat law exactly:
  it proves the accumulated viscosity required to reduce a positive band to a
  requested tolerance, proves every larger budget suffices, and proves that
  higher bands require strictly less time for the same error ratio. It is not
  wired into runtime before the bridge theorem closes.
- `GaussianPlanarMatrixODE.lean` has an explicit named boundary at the Gaussian
  conditional-expectation identity; it is not silently treated as a project
  axiom.
- No non-Gaussian generator, OU-specific weighted-Hodge inclusion, nonlinear
  stationarity, or global convergence theorem is currently proved.
- `PolynomialFlowCompletenessObstruction.lean` refutes the tempting bridge
  from Gaussian weighted divergence to all-point classical flow completeness:
  an explicit divergence-free polynomial field has a finite-time exploding
  trajectory. The full Hermite sector must therefore be realized through an
  independently verified Gaussian-a.e. regular Lagrangian flow, while a
  smaller classical core needs separate growth or Lyapunov hypotheses.
- `RegularFlowTangentDomain.lean` repairs the quotient-level part of that
  bridge. `RegularFlowCesaroTangent.lean` then derives global strong Koopman
  continuity and Bochner measurability for arbitrary finite `L^p` observables
  from a common conull set of continuous state trajectories and measure
  preservation, and proves the `L^2` tangent from the flow integral equation.
  External RLF existence and connection of its exact integral equation to the
  Lean trajectory remain explicit parents.
- `EndpointODEStability.lean` proves the minimal Bochner endpoint implication:
  a vanishing common `L¹` envelope for *advected* velocity differences controls
  the endpoint integrals and trajectories satisfying their integral equations.
  `ENDPOINT_ODE_STABILITY.md` records the moving-spike counterexample, so
  pointwise fixed-observation convergence is not promoted to endpoint
  convergence. `RadialTwistCharacteristicEndpointPromotion.lean` additionally
  separates the exact promotion gates: fixed-centre velocity convergence,
  moving/fixed tracking error, a common `L¹` time envelope, and the actual
  characteristic integral equation. The radial full fixed-centre parent,
  actual compact-preterminal characteristic, canonical `[0,1)` curve, and its
  every-time integral equation are now closed.
  `RadialTwistTerminalTubeTracking.lean` formalizes a smooth counterexample to
  automatic tracking, then derives a true terminal residual window and uses
  the actual quotient Lipschitz estimate plus Grönwall to propagate every
  genuine characteristic through that window. The remaining tracking input is
  precisely decay of the one-time entry mismatch as the window moves to one;
  the common refresh-uniform `L¹` envelope remains open.
  `RadialTwistPosteriorSpatialModulus.lean` supplies the explicit
  positive-variance Gaussian-kernel modulus and the denominator-aware
  two-branch quotient algebra. The denominator and numerator source-moment
  modules now integrate these bounds through the actual standard-Gaussian
  source, and `CompactPositiveQuotientGate.lean` supplies the compact positive
  floor-to-quotient estimate. The two parameter-continuity modules now close
  joint `(c,t,z)` continuity by dominated convergence, and the denominator
  module obtains an actual positive floor on each physical compact cylinder.
  `RadialTwistPosteriorVelocityCompactCylinder.lean` packages the resulting
  full posterior-velocity norm and spatial Lipschitz bounds.  For global
  preterminal continuation, `RadialTwistPosteriorVelocityGrowth.lean` keeps the
  exact likelihood and reduces the missing linear-growth estimate to the
  concrete conditional-moment bound
  `E[|X| | Z_t=z] <= A + B|z|`; it does not extrapolate a compact denominator
  floor to all observations. `RadialTwistOUContractedCoercivity.lean` then
  falsifies the tempting stronger lower bound with coefficient
  `a=(1-t)sqrt(1-c)` at an explicit physical cancellation point.  The true
  energy coefficient is `|a-t|`, yielding a product-norm tail separation only
  off the balance surface `a=t`; the balanced/caustic regime therefore needs a
  separate estimate. `RadialTwistPosteriorLocalCharacteristic.lean`
  now spends an explicit observation-ball margin, constructs Mathlib's
  `IsPicardLindelof` package for the actual quotient, and derives the local
  Picard integral equation from the resulting derivative and the fundamental
  theorem of calculus. `RadialTwistPosteriorCharacteristicUniqueness.lean`
  also exports compact-cylinder uniqueness for two actual solutions that stay
  in the same ball. The repaired CM4 conditional-moment theorem and CM5 maximal
  continuation now close no escape, compatible interval patching, and actual
  existence on every compact preterminal interval. Only terminal-uniform
  tracking/envelope constants remain open.
  The fixed-centre growth
  estimate and terminal-spike counterexample in
  `RadialTwistTerminalAdvectedEnvelope.lean` show that pointwise convergence
  cannot manufacture the required common `L¹` envelope.  Finally,
  `RadialTwistContractedReferenceCurve.lean` proves the conditional-kernel
  centre has exact constant secant slope. It remains a comparison curve rather
  than the actual characteristic, but the terminal-tube theorem now quantifies
  their difference by the entry mismatch and true residual.
  There is also a distinct two-parameter gate: the full fixed-centre theorem
  sends `epsilon = 1-t` to zero at fixed positive refresh `c`, whereas the
  viscosity generator first needs `c -> 0` at fixed preterminal `t`.
  `TWO_PARAMETER_LIMIT_LEDGER.md` separates these rows, and
  `TwoParameterLimitOrderObstruction.lean` certifies that such limit orders
  cannot be exchanged from pointwise information alone; it now proves there
  is no joint positive-corner limit for its obstruction profile. On the
  positive side, `RadialTwistPreterminalRefreshLimitAtom.lean` proves the
  contracted-centre shift has vanishing Gaussian exponent on the posterior
  scale. Consequently it cannot suppress a competing zero-noise coimage.
  `OUContractionFirstOrder.lean` identifies the distinct deterministic
  first-order centre secant `-(1-t)x/2`, without identifying it with the
  endpoint generator. At the midpoint caustic,
  `RadialTwistMidpointOddNumeratorCancellation.lean` proves the complete actual
  numerator is exactly zero for every positive refresh level by Gaussian odd
  cancellation. `RadialTwistMidpointPosteriorVelocity.lean` combines this with
  strict positivity of the actual denominator, proves the true quotient is
  identically zero and therefore tends to zero as `c -> 0+`, and formalizes
  the collapsed odd-`pi` caustic circles with their exact axis-normal
  derivative. `RadialTwistMidpointCausticLinearization.lean` upgrades this to
  the coordinate-free actual Frechet derivative
  `h |-> -kappa <x,h> Jx`, proving an exact tangential zero mode and a
  nondegenerate radial mode. The uniform quadratic remainder and Morse--Bott
  denominator asymptotic remain open.
  `PRETERMINAL_REFRESH_LIMIT_BLUEPRINT.md` therefore separates the regular
  finite-branch Jacobian-weighted average from the midpoint caustic's
  Morse--Bott scaling instead of forcing a false one-branch limit.  The
  unbounded radial phase has since reopened the finite-fiber premise:
  `RadialTwistFiniteRegularBranchQuotient.lean` is only the finite/truncated
  algebra parent, while `RadialTwistCountableRegularBranchQuotient.lean`
  formalizes the required Tannery gate for a countable fiber under explicit
  summable uniform majorants. The actual fiber is now fully enumerated.
  `CleanStratumGaussianLocalization.lean` supplies a reusable product-chart
  localization theorem and derives the countable selector inputs from
  integrable chart envelopes. The radial family still has to prove the
  remaining small-noise cross-phase envelope; that geometric tightness is not
  hidden in the interface.
- `ENDPOINT_UNIFORM_REMAINDER.md` refutes moments, bare smoothness, and
  conditional-expectation contraction as sufficient for an `o(c)` endpoint
  remainder. `UGD_CLASSICAL_CORE.md` derives the positive node on the concrete
  class “positive-affine plus compactly supported `C^6` gradient
  perturbation”: graph compactness, uniform log-semiconvex heat-denominator
  control, and an integrated `O(c^2)` quotient remainder. The OU-contracted
  inverse map, moving-characteristic comparison, endpoint ODE differentiation,
  and formal promotion remain open before LRH-4 can be promoted.

## Promotion rule

The next node is promoted only after all of its parents compile without
`sorry`, custom axioms, or opaque theorem shortcuts and after its theorem-level
prior comparison is recorded.  Numerical experiments may kill a conjecture or
suggest a lemma, but cannot promote it.  Venue claims remain closed until the
global and discrete theories are both proved and independent experts confirm
that the result crosses an established mathematical boundary.

The distinct proof-trust and hypothesis-content gates are itemized in
`ASSUMPTION_TRUST_AUDIT.md`. A clean `#print axioms` result is necessary but is
never sufficient for promotion.

## Dual mathematical/project impact gate

The programme is not complete merely because a theorem is formally correct.
It must pass two independent gates:

1. **Mathematical gate:** prove the rectification/Hodge bridge with explicit
   domains and remainders, extend it beyond local Gaussian algebra to a
   nonlinear polar-fibre theorem, obtain a sharp schedule and matching
   obstruction, and survive operator-level prior comparison.
2. **FlowA gate:** turn the proved spectrum into a computable estimator of
   gradient versus coexact error energy, then derive noise, restart-memory,
   and channel-freeze controls from that estimator. The policy must enter only
   through the existing `inference.noise_bias`, `adaptive_reflow`, and
   `channel_freeze` mechanism interfaces. It must beat the locked heuristic
   controller on a fixed multi-pocket panel without sacrificing protected
   GNINA, PoseBusters, QED, or materialization endpoints.

Until the analytic bridge is proved, any spectral controller is an explicitly
disabled research probe, not a production default. Until the fixed panel shows
a reproducible gain, the mathematical theorem has not demonstrated the
project-level qualitative leap requested here.

## Tao-style execution discipline

The programme adopts the useful proof-engineering discipline of the PFR
blueprint process:

- one central statement (`OUV-5/LRH`) owns an explicit dependency DAG;
- exploration, handwritten proof, formal proof, and prior-art status are four
  separate states and cannot promote one another;
- counterexamples are sought before generalization; false statements are
  narrowed or retired rather than rescued by post-hoc assumptions;
- classical inputs such as Gaussian Hodge theory remain named imports;
- Lean certifies stable atomic lemmas while every unresolved analytic interface
  stays visible in this blueprint rather than being hidden behind an axiom;
- FlowA controls are derived from theorem constants and compared with a locked
  baseline. Empirical gains cannot validate a false theorem, and a true theorem
  without material project impact does not pass the joint goal.

Run `scripts/check_nsr_trusted_boundary.sh` from the Lean project root before
promoting any node. It rejects source-level `sorry`, `axiom`, and `opaque`, and
rejects `sorryAx` or any non-whitelisted axiom in the exported theorem checks.
The whitelist contains only Lean's standard `propext`, `Classical.choice`, and
`Quot.sound` foundations.
