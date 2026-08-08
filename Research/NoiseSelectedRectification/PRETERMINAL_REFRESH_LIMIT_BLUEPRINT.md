# Preterminal Refresh Limit Blueprint

Status: R0 positive/negative gate, 2026-08-04. This blueprint concerns **fixed `t<1` and `c->0+`**. It does not reuse
the already proved fixed-`c`, `t->1` theorem. The two limits have different centres, scales, inverse geometry, and
domination obligations.

## Exact objects and limit order

Write

```text
T(x)       = affineRadialTwist kappa x,
F_t(x)     = (1-t)x + t T(x),
G_(c,t)(x) = (1-t)sqrt(1-c)x + t T(x),
sigma_c^2  = (1-t)^2 c,
rho        = standard planar Gaussian density.
```

For fixed `0<=t<1`, the full positive-noise denominator and numerator are

```text
D_c(z) = integral K_(sigma_c^2)(G_(c,t)(x),z) rho(x) dx,
N_c(z) = integral K_(sigma_c^2)(G_(c,t)(x),z)
                    ((T(x)-z)/(1-t)) rho(x) dx,
v_c(z) = N_c(z)/D_c(z).
```

The R0 question is the limit of `v_c` as `c->0+` with `t` fixed. By contrast,
`RadialTwistFullFixedCentreLimit.lean` fixes `c>0` and sends `t->1`. Its terminal root is the globally bijective `T`;
it cannot be substituted below.

## Minimum positive atom now closed

`RadialTwistPreterminalRefreshLimitAtom.lean` proves

```text
|G_(c,t)(x)-F_t(x)|_2^2 / (2 sigma_c^2)
  = c |x|_2^2 / (2(1+sqrt(1-c))^2) -> 0.
```

Thus the deterministic OU contraction is `o(sqrt c)` for every fixed source branch. It cannot exponentially suppress
a branch that reaches the same zero-noise observation. This is necessary for both the regular multibranch formula and
the caustic obstruction, but it is not a quotient limit.

`OUContractionFirstOrder.lean` also proves the distinct first-order identity

```text
(sqrt(1-c)-1)/c -> -1/2,
(G_(c,t)(x)-F_t(x))/c -> -(1-t)x/2.
```

This is one deterministic term in a future refresh generator. It is not the
derivative of the posterior quotient or the rectification endpoint.

## R0-A: regular-value theorem (countable branch route required)

The finite algebraic parent treats only a declared local/truncated regular
family. It must not be promoted to the complete fiber: the explicit midpoint
example below proves that a fixed regular fiber can be infinite. For a finite
truncation,

```text
F_t^(-1)({z}) = {x_1,...,x_J},
det DF_t(x_j) != 0.
```

Assume the roots are isolated by disjoint charts, `rho` is continuous at them, and the complement is quantitatively
negligible after Gaussian localization. The exact theorem target is

```text
D_c(z) -> sum_j rho(x_j)/|det DF_t(x_j)|,

N_c(z) -> sum_j [rho(x_j)/|det DF_t(x_j)|]
                 * (T(x_j)-z)/(1-t),

v_c(z) ->
  sum_j w_j (T(x_j)-x_j) / sum_j w_j,
  where w_j = rho(x_j)/|det DF_t(x_j)|.
```

The identity `(T(x_j)-z)/(1-t)=T(x_j)-x_j` follows from `z=F_t(x_j)` and `t<1`.

The moving-centre version must be stated separately. If

```text
z_c = G_(c,t)(x_0),    F_t^(-1)({F_t(x_0)})={x_0},
```

and the same uniform chart/tail hypotheses hold, the intended single-branch corollary is

```text
posteriorVelocity kappa c t z_c -> T(x_0)-x_0.
```

This is the exact noncaustic/core R0 target. Merely assuming `x_0` lies in `radialCore` is insufficient: the current
positive-mass overlap theorem shows that points in the exact core image can also receive outside-core preimages.

### Required parents for R0-A

1. **Refresh-to-zero geometry:** the new standardized-shift atom, plus `G_(c,t)->F_t` uniformly on each bounded source
   chart.
2. **Local inverse charts:** the existing core inverse may supply the chart containing `x_0`; every additional regular
   root needs its own inverse-function chart.
3. **Uniform Jacobian convergence:** `DG_(c,t)->DF_t` on each chart and determinant bounded away from zero.
4. **Parameter-dependent change of variables:** transform each local `G_(c,t)` contribution, not only the zero-noise
   restricted pushforward.
5. **Approximate identity:** normalized Gaussian convolution converges for the transformed scalar and vector densities.
6. **Complete complement control:** bounded annuli by positive image separation; unbounded tails by the true Gaussian
   first moment. Source-tail mass alone is not a conditional-quotient bound.
7. **Stable division:** a positive limiting denominator and the exact full numerator/denominator quotient.

`RadialTwistFiniteRegularBranchQuotient.lean` proves finite-sum and stable
quotient algebra only for a selected local/truncated regular family; its
enumeration deliberately has no exhaustiveness field. It is not an actual
global radial-twist theorem. Because the phase is affine in `r^2`, the
midpoint radial output oscillates at arbitrarily large radii; a nonzero regular
observation may therefore have countably many preimages.  Fiber cardinality is
now an active falsification gate.  If the finite-fiber premise fails, the
correct target is an absolutely convergent countable Jacobian-weighted series
with a proved truncation remainder, not a post-hoc finite-root hypothesis.
`RadialTwistCountableRegularBranchQuotient.lean` formalizes the corresponding
Tannery gate: branchwise limits can be summed only after scalar and vector
contributions share explicit summable, eventually uniform majorants.  The
index type now carries a hard `Countable` typeclass boundary, so countability
is enforced by the interface rather than suggested by its name.
`RadialTwistMidpointInfiniteRadialFibers.lean` proves at
`kappa=pi,t=1/2` that the actual output-radius equation has arbitrarily many
distinct roots, lifts them to distinct preimages of the same fixed vector
`(1,0)`, and proves the full fiber is `Set.Infinite`.  It also derives the
actual Jacobian determinant formula, proves every point of the complete fiber
is noncritical (including the bounded prefix), and embeds every finite cardinal
into the regular fiber. Hence the regular fiber itself is infinite: a finite
complete-fiber route is formally refuted even after critical roots are removed.

The geometric classification is now complete for this regular target. After
explicit phase shifts, the energy is strictly monotone on each rising and
descending half-period and has exactly one level-one root on each. Hence each
remote full period contains at most two scalar roots. A direct angular-kernel
argument proves that a scalar radius has a unique lift into the fixed vector
fiber, so the two canonical remote branch families exhaust every fiber point
with squared radius greater than four. The bounded prefix is finite, while
the full fiber is discrete, countable, and entirely noncritical.

The determinant estimate is uniform on every remote root:
`|det DF_(1/2)| > 1`. Both actual remote branches are therefore dominated by
the scalar majorant `exp(-2) * exp(-1)^n`; their vector numerators are dominated
by `(18 + 6n) * exp(-2) * exp(-1)^n`. Adjoining the finite low-radius prefix
proves scalar and vector summability for a complete subtype enumeration of the
actual `(1,0)` fiber. The file now instantiates
`RadialTwistCountableRegularBranchQuotient`: the zero-noise denominator is
positive and finite, and the weighted vector numerator is absolutely
summable. The remaining R0-A analytic gate is specifically the positive-noise
branchwise convergence with one eventually uniform summable majorant; it is no
longer a missing zero-noise classification or enumeration.

`RadialTwistMidpointPositiveNoiseRootTannery.lean` closes the first exact
positive-refresh atom inside that gate. At every point of the complete regular
fiber it identifies the Gaussian-peak-normalized actual positive-noise kernel
value with the contracted-centre attenuation, proves that attenuation lies in
`(0,1]` for physical noise and tends to one, and obtains one phase-uniform
summable majorant over both remote branch signs and the finite prefix. Scalar
and vector root atoms therefore instantiate the complete countable Tannery
quotient without a finite-fiber shortcut. This is not yet a local source
integral theorem by itself. `RadialTwistMidpointRegularLocalChart.lean` now
derives a genuine IFT chart at each fibre point and proves the exact
change-of-variables identity for its actual positive-refresh source integral.
The per-phase approximate-identity limit and complement decay are now closed.
The same phase-cell module also proves the actual Gaussian cell-mass tail, the
exact positive-refresh kernel-height bound, and one shared summable
quadratic-geometric scalar/vector majorant in the moderate-noise regime
`1/(n+1) <= c`. It reduces the full Tannery theorem exactly to the complementary
small-noise regime `c < 1/(n+1)`. A matched diagonal-spike counterexample proves
that per-phase convergence plus the complete moderate estimate still does not
control this regime. The remaining input is therefore a quantitative local
output-coercivity/Jacobian-cancellation estimate, not another IFT existence
statement or a crude annulus-mass estimate. The small-noise zero-noise geometry
is now closed on every remote target-energy band
`1/2 <= midpointRadialEnergy R <= 3/2`, the exact midpoint Jacobian satisfies
`2 < |det DF|`, uniformly in phase; level uniqueness, half-cell injectivity,
measurability, and the exact Jacobian area formula are proved without the false
claim that the entire descending cell is monotone. What remains is comparison
with the positive-noise OU-shifted kernel and output-gap suppression off this
energy band.

Current promotion order:

1. **R0-A0 — complete fiber classification:** Lean-closed.
2. **R0-A1 — complete scalar branch majorant:** Lean-closed.
3. **R0-A2 — complete vector branch majorant:** Lean-closed.
4. **R0-A3 — positive-noise uniform Tannery domination:** root atoms, one-root
   local CoV/Laplace limits, per-cell complement decay, and a simultaneous
   moderate-noise majorant are closed. The small-noise
   Jacobian coercivity, level uniqueness, half-cell injectivity, measurability,
   and the exact area formula on the target band are closed. OU kernel
   comparison and band-complement output-gap control remain open.
5. **R0-A4 — countable weighted quotient:** assembly instantiated and fires
   once R0-A3 is supplied.

The finite-root theorem remains a valid local/truncated algebra parent and must
still precede any unique-root corollary. Otherwise a single-branch proof may
hide a global uniqueness assumption inside one chosen inverse.

## R0-B: midpoint caustic theorem

At `t=1/2`, `z=0`, and `kappa>0`, the zero-noise map has the regular core root `x=0` and caustic circles

```text
R_kappa = {r>0 : kappa(r^2-4)=(2n+1)pi for some integer n}.
```

Every point on such a circle satisfies `T(x)=-x` and `F_(1/2)(x)=0`; its determinant vanishes in the tangential
direction. `RadialPosteriorBranchGate.midpoint_outside_likelihood_multiplier_tendsto_one` already proves that the
OU-contracted likelihood penalty of one explicit outside caustic branch tends to zero. Therefore the regular-value
Jacobian sum is inapplicable.

The exact caustic target has two layers:

```text
sqrt(c) D_c(0) -> A_kappa in (0,infinity),
N_c(0) = 0 for every physical c,
therefore v_c(0) = 0 and v_c(0) -> 0.
```

The proposed coefficient to verify by a handwritten Morse--Bott/Laplace calculation is

```text
A_kappa = sum_(r in R_kappa)
  2 sqrt(2 pi) rho(r) / (kappa r).
```

Here `rho(r)=(2pi)^(-1) exp(-r^2/2)`.  The one-circle normalization is now
independently Lean-certified in
`RadialTwistMidpointOneCircleFullNormal.oneCircleFullTubeCoefficient_eq_candidate`:
the fixed-window limiting profile is integrable in the normal coordinate, its
full Gaussian integral is exact, symmetric normal windows exhaust it, and the
result equals `2 sqrt(2 pi) rho(r)/(kappa r)` for positive `kappa,r`.  This
normalization is now attained by the *actual positive-refresh tube* as well:
`RadialTwistMidpointOneCirclePrelimitTail` supplies an epsilon-independent
integrable normal majorant and removes the expanding cutoff `delta/epsilon`,
while `RadialTwistMidpointOneCircleAngularLift` derives exact angular
invariance and integrates a full period.  This validates one complete-circle
summand, not the limit/sum interchange or the complete series asymptotic.

The numerator identity should be attacked first: `T`, `G_(c,t)`, and the source Gaussian are odd/even compatible at
observation zero, so the full Bochner integrand is odd. This proves a true velocity statement but does not expose the
caustic posterior mass. The rescaled denominator is the scientifically relevant multibranch theorem: a one-dimensional
critical manifold has `c^(-1/2)` density scaling and dominates the `O(1)` regular core root.

### Required parents for R0-B

1. use the proved exact integer parametrization and countability of the full
   caustic-radius set, its finite physical negative-phase prefix, and its
   strictly separated Gaussian-summable nonnegative-phase tail;
2. introduce radial/angular coordinates without discarding the origin branch;
3. derive the normal derivative `|d(r cos(phi(r)/2))/dr|=kappa r^2` on each caustic circle;
4. use the proved two-dimensional tubular-coordinate Jacobian, area-factor
   bounds, and circle-uniform linear normal comparison.  The actual fixed-`U`
   Gaussian normal integration atom is now proved: after `c=epsilon^2` and
   `h=epsilon u`, it retains the source Gaussian radial factor, the exact
   `|r+h|` Jacobian, and the actual positive-refresh likelihood.  The limiting
   profile's `U->infinity` Gaussian tail and exact candidate coefficient are
   also proved.  The actual physical cutoff `|u|<=delta/epsilon` is removed by
   an epsilon-uniform integrable majorant, and rotation equivariance lifts the
   normal fibre to a complete angular period.  The source estimate now retains
   `exp(-r^2/8)`, the compact and Gaussian normal masses are evaluated and
   bounded explicitly, and Tannery is proved for the actual selected tubes on
   the infinite positive-phase tail.  The physical negative-phase prefix is
   realized by actual proof-selected tubes, its finite-sum limit is proved, and
   the two pieces are assembled into the full physical integer-phase tube-series
   limit.  The proof-selected widths are now lattice-safe as well as
   majorant-safe.  Their actual source annuli are measurable and pairwise
   disjoint, and the full rescaled posterior is exactly their source-set
   integral series plus an explicitly retained complement.  Exact polar and
   affine substitutions identify each actual source-set summand with the
   existing normal-coordinate summand; the factor change is explicitly the
   Jacobian `dq=epsilon du`, not a normalization guess.  An exact reindexing,
   including the finite negative prefix and zero-phase de-duplication, then
   transfers the existing Tannery limit to the actual measurable source-tube
   series.  The complement is
   split exactly at `R(epsilon)=-4 log epsilon`, and its tail is `O(epsilon)`.
   The original bounded complement has no positive uniform gap because it
   contains the zero-centre origin.  After the proved scale-matched energy
   widening, its energy-separated part is `O(epsilon)`.  The low-energy origin
   branch is now confined to a squared-radius `O(epsilon^2 |log epsilon|)`
   microball and contributes `O(epsilon)+O(-epsilon log epsilon)`, while the
   explicitly added halo is `O(epsilon)`.  Exact polar and affine substitutions
   now identify the adaptive source annuli with their normal-coordinate
   contributions.  The finite negative prefix, zero-phase de-duplication, and
   positive infinite tail are assembled with a phase-uniform Tannery theorem,
   proving that the adaptive tube-union integral and the proof-selected
   physical series have vanishing difference.  A global `O(epsilon)`
   high-energy complement bound then closes the full-source rescaled
   denominator limit to `fullPhysicalIntegerPhaseTubeLimit pi pi_pos`;
5. show noncaustic radii and radial tails are `o(c^(-1/2))`;
6. prove exact odd cancellation of the full vector numerator at `z=0`.

This caustic theorem and R0-A are complementary. R0-A cannot be extended by setting a determinant to zero, and R0-B
cannot be used at an arbitrary regular observation.

## Existing theorem-by-theorem gap

| Existing result | What it closes | What it does not close for R0 |
|---|---|---|
| `ouContractedInterpolation_sub_straightInterpolation` | Exact centre mismatch | No scale comparison or posterior integration |
| `RadialTwistPreterminalRefreshLimitAtom` | Mismatch is negligible on the posterior standard-deviation scale | No local mass, Jacobian weight, or quotient limit |
| `straightInterpolationCoreInverse_*` | Relative inverse and Lipschitz control on the zero-noise core image | No positive-`c` inverse, global uniqueness, or outside branch exclusion |
| `RadialTwistCorePushforward` | Exact density of the restricted zero-noise core pushforward | Full pushforward can contain overlapping outside contributions |
| `posteriorDenominator_pos/lt_top` | Pointwise positive finite denominator for each `c>0` | No `c->0` normalization or lower bound |
| `posteriorNumeratorIntegrand_integrable` | Fixed-parameter Bochner existence | Its majorant is not uniform as `c->0` |
| `RadialTwistCoreOverlap` | A robust outside/core overlap with positive Gaussian source mass | No asymptotic branch weights |
| `RadialPosteriorBranchGate` | One genuine caustic branch has likelihood multiplier tending to one | Pointwise branch comparison is not an integrated caustic law |
| `PosteriorMultibranchQuotient` and `RadialTwistFiniteRegularBranchQuotient` | Exact two-part or finite-truncation algebra once branch masses/numerators are known | No exhaustive global fiber statement; no countable-branch asymptotics |
| `RadialTwistMidpointInfiniteRadialFibers` | Complete fixed-target regular fiber: rising/descending uniqueness, finite low-radius prefix, two-branch remote classification, countable enumeration, and summable scalar/vector Jacobian weights | This is the zero-noise branch law; it does not identify positive-noise local source integrals |
| `RadialTwistMidpointPositiveNoiseRootTannery` | Constructs a genuine IFT inverse at every regular root; identifies the actual normalized root likelihood with OU attenuation; proves phase-uniform scalar/vector domination and the complete root-atom quotient limit | A kernel value at a root is not yet its local inverse-chart integral |
| `RadialTwistMidpointRegularLocalChart` | Derives an open IFT chart and a positive target box at every actual regular fibre point, keeps the Jacobian nonzero on the pulled-back compact source, and proves an exact change-of-variables identity for the genuine positive-refresh local source integral | The approximate-identity limit and a phase-uniform summable majorant for the complete countable chart family remain open; one derived chart is not a full posterior quotient |
| `RadialTwistMidpointRegularLocalLaplace` | Proves exact likelihood-scale rescaling and dominated convergence for the genuine scalar source integral on every derived regular chart, with the correct Gaussian/Jacobian branch weight | It is a per-root theorem; it does not justify an infinite chart sum or complement exhaustion |
| `RadialTwistMidpointRegularLocalNumerator` | Proves the matching vector change of variables, exact rescaling, and arbitrary-root DCT to the Jacobian-weighted branch numerator | It is likewise per-root; it does not supply phase-uniform prelimit domination |
| `RadialTwistMidpointRegularLocalFamily` | Instantiates both remote chart families, finite-prefix scalar/vector convergence, summable limiting branch majorants, and exact chart-union-plus-complement identities | Formal shrinking-width and Tannery-spike counterexamples show that these facts alone do not license the infinite prelimit chart sum |
| `RadialTwistMidpointRegularPhasePartition` | Replaces overlapping IFT-chart unions by explicit measurable pairwise-disjoint half-period cells, proves exact scalar/vector integral-to-`tsum` identities, and specializes the Tannery gate to the actual branch majorant | The actual cell theorem still needs off-chart remainder decay and one phase-uniform prelimit bound; pointwise eventual bounds are formally insufficient |
| `RadialTwistMidpointTargetCompactGap` | Proves that the true unscaled scalar likelihood and vector numerator vanish on every fixed compact source set disjoint from the midpoint target fiber, retaining kernel height, OU centre shift, and the actual response | It supplies a fixed-compact complement atom, not a phase-uniform family; phase-safe neighborhoods and a summable simultaneous bound remain necessary |
| `RadialTwistMidpointRegularPhaseSafeNeighborhood` | Constructs phase-safe neighborhoods, proves cell convergence and a shared moderate-noise majorant, gives the two-regime reduction and spike obstruction, and proves Jacobian coercivity, level uniqueness, half-cell injectivity, measurability, and an exact area formula on the small-noise target band | The infinite `tsum` now needs positive-noise OU-kernel comparison on that band plus output-gap control on its complement; pointwise limits and the moderate regime cannot imply it |
| `RadialTwistMidpointCausticTubeCoordinates` | Actual polar tube chart, Fréchet derivative, Jacobian area factor, and circle-uniform two-sided normal comparison | No change-of-variables integral, rescaled Gaussian limit, or sum over caustic radii |
| `RadialTwistMidpointOneCircleGaussianScaling` | Exact `epsilon^2` kernel-height cancellation, actual rescaled centre limit, source-Gaussian/Jacobian pointwise limit, and fixed-window DCT | No expanding-cutoff, tube-complement, or circle-series theorem by itself |
| `RadialTwistMidpointOneCircleFullNormal` | Integrability and exact full-line Gaussian integral of the one-circle limiting normal profile; exhaustion by symmetric windows; exact equality with `2 sqrt(2 pi) rho(r)/(κr)` for positive `κ,r` | The `U->infinity` theorem is for the limiting profile, not a prelimit-uniform tail bound; no tube-complement or circle-series theorem |
| `RadialTwistMidpointOneCirclePrelimitTail` | Actual-centre normal lower bound, epsilon-independent integrable majorant on the physical tube, and DCT with the expanding cutoff `|u|<=delta/epsilon` | One angular fibre only; no tube-complement or circle-index-uniform domination |
| `RadialTwistMidpointOneCircleAngularLift` | Exact rotation invariance of the actual positive-refresh integrand and the full-period one-circle limit with the calibrated Morse--Bott coefficient | One fixed circle only; no complement or countable limit/sum exchange |
| `RadialTwistCausticRadiusSummability` | Exact integer parametrization/countability; finite physical negative-phase prefix; exact tail spacing; absolute summability and strictly positive total mass of the complete physical integer-phase Gaussian coefficient with the normal-derivative `1/(κr)` factor (the radius-zero phase is excluded rather than divided by zero) | Does not yet justify the tube integral asymptotic or limit/sum interchange |
| `RadialTwistCausticTubeDisjointness` | Exact integer-lattice difference, uniform phase separation, and pairwise disjoint sufficiently narrow squared-radius tubes | Geometric partition only; no likelihood estimate on the complement |
| `RadialTwistMidpointCircleSeriesTannery` | Exact normal-envelope mass, an explicit full-angle phase bound retaining `exp(-R/8)`, summability over all physical integer phases, actual selected-tube bounds, Tannery for the infinite positive-phase tube series, finite negative-prefix continuity, and their full physical integer-phase tube-series assembly | Requires the source-space bridge and complement theorem supplied by the later modules |
| `RadialTwistMidpointCausticTubeDecomposition` | Strengthens every proof-selected width by a dimensionally correct lattice-safe bound; constructs measurable pairwise-disjoint physical source annuli; proves their actual `sqrt(c)`-rescaled denominator set-integral `tsum` equals the integral on their `iUnion`; and splits the full posterior exactly into that series plus the named set-difference complement | Does not by itself identify source summands with normal coordinates or control the complement |
| `RadialTwistMidpointCausticTubePolarBridge` | Proves the exact polar integral on each annulus, the affine radial substitution, the scale identity `dq=epsilon du`, termwise equality with `fullAngularPhysicalTubeContribution`, exact reindexing through the finite negative prefix and natural positive tail, and the Tannery limit of the actual measurable source-tube series | Does not control the explicit source complement |
| `RadialTwistMidpointCausticTailSchedule` / `RadialTwistMidpointCausticComplementExhaustion` | Uses `R(epsilon)=-4 log epsilon`, splits the explicit complement exactly into bounded and tail parts, bounds the actual `epsilon D` tail by `(2/pi)epsilon`, and proves that tail tends to zero | The bounded complement still touches the origin and proof-selected tube boundaries, so a fixed compact noncaustic theorem cannot be applied wholesale |
| `RadialTwistMidpointExpandingCompactGapAudit` | Formally refutes a positive gap on the original expanding complement using the zero-centre origin; introduces the scale-matched low-energy widening and proves the remaining bounded complement contributes at most `(2/pi)epsilon` | The added low-energy widening itself still has to be decomposed into the regular-origin contribution and phase-uniform caustic tubes; the theorem does not erase that region |
| `RadialTwistMidpointLowEnergyWideningCover` | Gives an explicit disjoint origin-plus-all-integer adaptive tube cover of the low-energy region, proves the regular-origin contribution is at most `(2/pi)epsilon+(16/pi)(-epsilon log epsilon)`, and proves the added halo tends to zero | The adaptive tube integrals must still be compared with the proof-selected physical tube series; set inclusion alone is not a limit/sum theorem |
| `RadialTwistMidpointAdaptiveTubeSeries` | Proves phase-uniform normal coercivity, a summable all-integer majorant, exact source-annulus polar/affine identities, convergence of the actual adaptive tube union to the proof-selected physical series, a global high-energy complement bound, and the full-source rescaled denominator limit | This is the exact midpoint caustic target; it does not imply the arbitrary-regular-observation theorem or either later limit order |
| `FiniteStratifiedGaussianPosteriorSelection` | For a finite family with positive coefficients and explicit noise powers, proves minimum-normal-codimension selection, coefficient-weighted ties, vanishing higher-codimension weights, and the circle-over-point specialization | This is finite asymptotic algebra, not a general Morse--Bott/coarea theorem; infinite strata still require tightness and a genuine branchwise asymptotic |
| `CountableStratifiedGaussianPosteriorSelection` | Extends codimension selection to countable strata under summable denominator control, proves minimum-layer mass tends to one and higher-layer mass to zero, handles controlled remainders, and proves Banach-valued posterior barycenter convergence under an independent summable numerator majorant | It assumes branch/observable asymptotics and uniform domination; the regular radial phase family must still instantiate those hypotheses geometrically |
| `RadialTwistMidpointNoncausticCompactGap` | Exact complete zero-set classification (origin plus odd-phase circles), an attained positive midpoint-output gap on every compact set avoiding it, an explicit small-refresh condition retaining half that gap for the actual OU-contracted midpoint, and the resulting `exp(-m²/(2 epsilon²))` rescaled-kernel bound | No gap uniform over expanding compacts and no integrated unbounded Gaussian-tail estimate |
| `RadialTwistMidpointNoncausticCompactIntegral` | Integrates the actual rescaled positive-refresh kernel on every fixed compact noncaustic source set, proves its explicit `exp(-m²/(2 epsilon²))` bound and zero limit, and gives the uniform unbounded-tail bound `(2/pi) exp(-R/2)` against the true standard-Gaussian source | The fixed compact must still be matched to the proof-selected disjoint tube union; the iterated compact/tube/tail decomposition has not yet been identified with the full posterior integral |
| `PlanarMehlerKernel` | Kernel normalization, positivity, compact bounds | Its fixed-parameter bounds degenerate in the refresh limit |
| terminal fixed-window/annulus/full-centre files | `t->1` at fixed `c` | Wrong limit order, unique terminal map, and different shrinking scale |

## Removed-hypothesis counterexample gate

Every R0 statement must survive the following deletion tests.

1. **Remove global unique-root/finite-branch control:** the result becomes a Jacobian-weighted branch average or an
   infinite summable branch law, not the drift of the selected core inverse.  For the current unbounded radial phase,
   finiteness itself must be proved or refuted before the finite enumeration is instantiated.
2. **Remove noncriticality:** the midpoint caustic has a continuum of roots, determinant zero, and `c^(-1/2)` rather
   than `O(1)` denominator scaling.
3. **Remove outside-complement control:** `RadialTwistCoreOverlap` refutes a full posterior formula based only on the
   restricted core density.
4. **Remove source-density positivity/continuity:** a branch may disappear or acquire a different leading weight.
5. **Remove tail tightness:** remote approximate preimages can contribute after normalization even when their raw
   source mass is small.
6. **Set `t=1`:** the positive-noise variance is zero and the problem becomes the separate terminal boundary layer.
7. **Approach `c` without `c>0`:** the Gaussian kernel is not a physical density and the denominator theorems do not
   apply.
8. **Replace moving `z_c` by fixed `z` silently:** the shift is negligible only after the standardized atom is proved;
   equality is false at positive `c`.

The explicit midpoint circle is the negative gate for any proposed theorem that mentions only “an inverse branch.”
The nonsymmetric-window and boundary examples in `RADIAL_TWIST_LOCAL_QUOTIENT_STRESS_TEST.md` remain negative gates
for local truncations.

## Prior-theorem identity boundary

The following ingredients are classical and should not be presented as Flow Theory novelty:

- Gaussian approximate identities at Lebesgue points;
- the area/coarea formula and the regular-value density
  `sum rho(x_j)/|det DF_t(x_j)|`;
- parameter-dependent dominated convergence on isolated inverse charts;
- Morse--Bott/Laplace scaling normal to a critical manifold;
- odd-integrand cancellation under a symmetric Gaussian law.

The project-specific work is to instantiate those theorems for the exact `c`-dependent contracted map, retain all
radial branches, prove the global Gaussian-tail exchange, and connect the resulting quotient to the later actual
characteristic. Hertrich--Chambolle--Delon smoothing results concern rectifiability, marginal preservation, and a
best-iterate loss bound; they do not supply this pointwise regular/caustic posterior asymptotic. This distinction is a
bounded identity result, not a novelty decision.

## Promotion order

```text
R0-atom: standardized contraction shift                     [Lean closed]
  -> R0-A0a: rising half-period existence + uniqueness      [Lean closed]
  -> R0-A0b: descending half-period + low-radius classification [Lean closed]
  -> R0-A1: complete countable scalar branch majorant       [Lean closed]
  -> R0-A2: complete countable vector branch majorant       [Lean closed]
  -> R0-A3a: positive-noise root-atom Tannery domination    [Lean closed]
  -> R0-A3b: one-root genuine local chart and CoV            [Lean closed]
              scalar/vector local Laplace limits              [Lean closed]
  -> R0-A3c: disjoint half-period phase-cell partition        [Lean closed]
              phasewise off-chart decay                       [Lean closed]
              simultaneous moderate-noise majorant            [Lean closed]
              small-noise coercivity/Jacobian majorant        [open]
  -> R0-A4: countable weighted root quotient                [Lean closed]
             full regular posterior quotient                [open on A3b/complement]

Finite branch sums remain reusable truncation lemmas inside R0-A1/A2; they
are not a competing global route.

R0-negative: midpoint likelihood branch survives            [Lean closed]
  -> R0-B1: exact odd numerator cancellation                 [Lean closed]
  -> R0-B2a: one caustic-circle fixed-rescaled-window asymptotic [Lean closed]
  -> R0-B2b: exact limiting normal integral/candidate constant [Lean closed]
  -> R0-B2c: prelimit-uniform rescaled-normal tail [Lean closed]
  -> R0-B2d: full angular lift and disjoint tube geometry [Lean closed]
  -> R0-B2e: compact noncaustic zero-set/gap [Lean closed]
  -> R0-B2f: fixed-compact noncaustic integral suppression [Lean closed]
  -> R0-B2g: uniform unbounded source-tail suppression [Lean closed]
  -> R0-B2h: measurable tube/complement partition, exact polar bridge,
             adaptive/proof-selected comparison, and high-energy exhaustion
             [Lean closed]
  -> R0-B3: summation over all circles plus tail              [Lean closed]
  -> R0-B4: rescaled denominator and caustic posterior velocity [Lean closed]
```

Neither branch may be promoted to an ODE endpoint or a Brenier selector. After R0, the actual-characteristic
regularity, Picard/RLF realization, and endpoint envelope remain separate C2 gates.
