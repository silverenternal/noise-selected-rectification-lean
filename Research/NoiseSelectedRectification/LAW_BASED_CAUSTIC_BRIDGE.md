# Law-Based Generator Across Interpolation Caustics

Status: proof blueprint, 2026-08-04. This note replaces the refuted global-
inverse route by a measure-first route. It is not a proof that the nonlinear
rectification generator exists.

## 1. Primitive that survives noninjectivity

For a source law `gamma`, a map `T`, and

```text
F_t(x) = (1-t)x+tT(x),       mu_t = (F_t)_# gamma,
```

define the velocity by the joint law, not by `F_t^(-1)`:

```text
v_t(F_t(X)) = E[T(X)-X | F_t(X)].
```

Equivalently, `v_t mu_t` is the vector measure obtained by pushing
`(T-Id)gamma` through `F_t`. This definition remains meaningful when `F_t` is
many-to-one. Conditional Jensen gives the caustic-safe estimate

```text
integral |v_t|^2 dmu_t <= integral |T-Id|^2 dgamma.         (L0)
```

For every compactly supported smooth test function, differentiation before
conditioning gives the weak continuity equation

```text
d/dt integral phi dmu_t = integral grad(phi) dot v_t dmu_t. (L1)
```

Thus midpoint noninjectivity does not invalidate the law curve. It invalidates
only formulas that select one inverse branch without proving that the result
agrees with the conditional law.

## 1.1 OU-refreshed action: the noncircular endpoint route

For the finite-refresh coupling, let

```text
U_c = sqrt(1-c) X + sqrt(c) W,
Y = T(X),
Z_t^c = (1-t)U_c+tY,
b_t^c(Z_t^c) = E[Y-U_c | Z_t^c].
```

The same conditional Jensen argument is uniform in the singular terminal
parameter:

```text
integral |b_t^c|^2 d Law(Z_t^c)
    <= E |Y-U_c|^2
    <= 2 E|Y|^2 + 2 E|U_c|^2.                              (L0-OU)
```

For a fixed-pushforward fibre with uniformly bounded second moments, the
right-hand side is independent of `t` and `c`. Cauchy--Schwarz in time then
gives a uniform finite action bound. This is the correct first endpoint
object: a superposition/dynamic plan can have absolutely continuous paths and
an a.e. terminal value without selecting a single inverse branch or requiring
a pointwise terminal envelope.

This does **not** yet produce a deterministic rectification map. Conditional
expectation gives an `L2` equivalence class, whereas a map endpoint requires a
regular representative, compression, and uniqueness (for example through a
regular-Lagrangian-flow theorem). It also does not prove `c -> 0` convergence:
that requires uniform integrability of the *velocity error*, not only the
uniform action of the velocity. Thus (L0-OU) replaces the circular
entry-mismatch subgoal, but it does not bypass LC4--LC5.

### Formal status of the OU coupling

`LawBasedOUEnergy.lean` now instantiates the finite-refresh law rather than
leaving (L0-OU) at the level of symbols.  Its source is
`standardGaussianMeasure.prod standardGaussianMeasure`; the two coordinates
are the independent planar variables `X,W`, and the file defines the actual
radial target `Y=Tκ(X)`, `U_c`, `Z_(c,t)`, `sigma(Z_(c,t))`, and the literal
sample-space conditional expectation.  Lean proves that each raw object has
finite `L²` norm and

```text
|| E[Y-U_c | sigma(Z_(c,t))] ||_L2 <= || Y-U_c ||_L2.
```

It also proves the coarse but genuine uniform cap, for every `0<=c<=1` and
every interpolation time,

```text
|| E[Y-U_c | sigma(Z_(c,t))] ||_L2 <= 3 ||X||_L2 + ||W||_L2.
```

The proof uses the concrete radial target bound `||Tκ(X)||≤2||X||`, the two
independent Gaussian coordinates, and `|sqrt(1-c)|,|sqrt(c)|≤1`; it assumes no
unproved OU-moment oracle.  It is deliberately coarse.  Establishing the
sharper exact-law version of (L0-OU) remains worthwhile, as does every
joint-time, superposition, or RLF step.  Those gaps stay explicit rather than
being hidden in an endpoint claim.

At every fixed `(c,t)`, the selected conditional-expectation representative
now satisfies a formal Doob--Dynkin factorization

```text
E[Y-U_c | sigma(Z_(c,t))] = b_(c,t)(Z_(c,t))
```

for a strongly measurable `b_(c,t)` on observation space.  This is an exact
equality for Lean's chosen representative, not a heuristic inverse-branch
formula.  It does *not* give a jointly measurable choice in `(t,z)`, which is
the remaining prerequisite for a dynamic plan or a deterministic RLF.

### Formal terminal-trace bridge

`FiniteActionPathEndpoint.lean` now closes the purely analytic half of the
next bridge.  For a trajectory satisfying the literal Bochner equation

```text
gamma(t) = gamma(0) + integral_(0,t] v(s) ds,
```

finite `L²` action of `v` on `[0,1]` implies integrability and proves that
`gamma(t)` has the stated terminal trace as `t -> 1` within the physical time
interval.  The theorem is deliberately conditional: the fixed-time bound in
`LawBasedOUEnergy.lean` does not provide joint measurability in `(t,omega)`,
a dynamic plan, or the path integral equation.  Those are now the exact
remaining hypotheses for a superposition/RLF application, rather than an
unidentified endpoint gap.

### Candidate posterior calibration is now a finite criterion

`ConditionalVelocityIdentification.lean` formalizes the exact check needed
before treating the existing radial posterior quotient as this representative.
For every Borel observation event `A`, one must prove

```text
int_(Z^-1(A)) posteriorVelocity(Z) dP
  = int_(Z^-1(A)) (Y-U_c) dP.
```

Together with strong measurability and integrability of the candidate, this
implies equality almost everywhere to the literal conditional expectation.
This leaves a substantive Fubini/change-of-variables calculation—not a
placeholder—using the positive-noise kernel and product Gaussian law.  It
also makes clear that branch-mixture algebra alone cannot certify the
conditional velocity.

## 2. Radial-twist core/tail split

Fix a small angle budget `0<alpha<alpha_0` and `|kappa|<alpha/4`. Split at

```text
B_(kappa,alpha) = {r^2 <= 4+alpha/|kappa|}.
```

On this ball, both the twist angle and the radial derivative contribution to
`DT_kappa-Id` are uniformly small. The intended core lemma is a quantitative
bound

```text
sup_B ||DT_kappa-Id|| <= delta(alpha) < 1.                 (C0)
```

It makes every straight interpolation `F_t` injective on the convex core and
gives a uniform inverse-Jacobian bound there. The complement has exact planar
Gaussian scale

```text
gamma(B^c) = exp(-2) exp(-alpha/(2|kappa|)).               (T0)
```

Polynomially weighted versions of `(T0)` are still `o(|kappa|^N)` for every
fixed `N`. This is the correct use of the rare caustic: it may close a weighted
remainder after the quotient and flow estimates are proved, but it cannot
restore a global inverse.

## 3. Conditional tail control and its limit

Write `D=T(X)-X=D_core+D_tail`. Conditional expectation is linear and
contractive, hence

```text
||E[D_tail | F_t(X)]||_(L2(mu_t)) <= ||D_tail||_(L2(gamma)). (T1)
```

This controls velocity magnitude without dividing by a density near a fold.
It does **not** control spatial derivatives of `v_t`, uniqueness of its ODE,
or stability of the rectified endpoint. Those require an independent
Sobolev/RLF or one-sided-Lipschitz estimate. Treating `(T1)` as an ODE estimate
would repeat the weak-regularity error already refuted in
`ENDPOINT_UNIFORM_REMAINDER.md`.

## 4. Promotion ladder

The nonlinear route is split into atomic nodes:

1. **LC0 — law curve [explicit radial flow complete]:**
   `GaussianRadialTwistFlow.lean` proves the pointwise equation and initial
   strong Gaussian-`L²` tangent. `GaussianRadialTwistGlobalLpFlow.lean`
   propagates the tangent through the exact Koopman group to every time and
   identifies the centered geometric orbit with both the Bochner primitive
   and pointwise-integral `L²` class by uniqueness of primitives. This is the
   explicit radial law curve, not yet the OU-rectification endpoint.
2. **LC1 — null/rare critical set [Lean complete]:**
   `RadialTwistCausticLaw.lean` proves the exact caustic circle has zero
   standard-Gaussian measure, derives the exact Gaussian radial tail and exact
   core-tail probability, and connects it to the beyond-all-orders scalar
   theorem in `CausticGaussianTail.lean`. This does not restore a global
   inverse or prove bounded posterior densities.
3. **LC2 — quantitative core [global injective-core gate complete]:**
   `RadialTwistCoreBounds.lean` proves the angle and radial coefficient bounds
   giving a combined `5 alpha` budget. `RadialTwistCoreJacobian.lean` proves
   the true derivative of the straight interpolation, its exact determinant
   identity, `|det DF_t-1|≤3alpha/2`, and pointwise invertibility for
   `alpha<2/3`. `RadialTwistCoreInjectivity.lean` works in the actual product
   max norm, proves `||D(T_kappa-Id)||≤18alpha`, convexity of the Euclidean-
   radius core, the lower Lipschitz bound
   `(1-18alpha)||y-x||≤||F_t(y)-F_t(x)||`, and global core injectivity for
   `alpha<1/18`. `RadialTwistCoreInverse.lean` defines the inverse only on the
   exact core image, proves `Set.InvOn`, inverse Lipschitz constant
   `(1-18alpha)⁻¹`, and inverse-composition stability without any whole-plane
   surjectivity claim. `RadialTwistCorePosteriorGate.lean` additionally proves
   restricted determinant-weighted change of variables and a uniformly
   positive inverse-Jacobian denominator with explicit quotient amplification.
   This is only the zero-noise denominator atom; it is not the positive-noise
   OU heat quotient.
   `RadialTwistCorePushforward.lean` further proves the exact restricted
   Gaussian Radon--Nikodym identity
   `F_t#(gamma|core)=(volume|F_t(core)).withDensity q_core`, with the inverse
   only measurable on its exact image. `RadialTwistCoreOverlap.lean` proves
   that the outside contribution is not merely possible: a positive-Gaussian-
   mass outside neighborhood maps into the exact core image at midpoint.
   `RadialTwistFullPushforwardDecomposition.lean` therefore keeps the exact
   core-plus-outside measure under arbitrary nonnegative kernels.
   `PlanarMehlerKernel.lean` formalizes the concrete Lebesgue and Gaussian-
   relative kernels and bounded-set lower bounds. Finally,
   `RadialTwistOUContractedMap/Injectivity.lean` prove that positive noise
   changes the deterministic centre from `F_t` to `G_(c,t)`, derive its true
   derivative and sharp core lower-Lipschitz factor, and certify the
   `c=1,t=0` collapse. `RadialTwistPositiveNoisePosterior.lean` then proves the
   exact contracted core/outside denominator split and fixed-parameter
   strict positivity/finiteness.
   `OUPosteriorBoundaryLayer.lean` supplies the counterexample-first endpoint
   correction: for variance `(1-t)^2 c`, every fixed off-diagonal kernel value
   is smaller than every power of `1-t`, so the bounded-set lower bound cannot
   be endpoint-uniform. It proves the exact two-dimensional boundary scaling
   `(1-t)^2 K((1-t)^2 q)=(2πc)^{-1}exp(-q/(2c))` and records that the common
   kernel-height factor cancels in a quotient while the numerator response
   retains a separate `(1-t)^{-1}`. The remaining LC2 obstruction is therefore
   a localized, branch-complete denominator mass estimate and an order-`1-t`
   numerator cancellation for `G_(c,t)`, not a fixed-set kernel infimum.
   `MultibranchLikelihoodAmplification.lean` adds the necessary posterior
   weighting gate. In an abstract two-branch Gaussian model an outside prior
   `p_epsilon=exp(-a/epsilon)` is beyond every algebraic order, yet a likelihood
   ratio `L_out/L_core=p_epsilon^{-1}` leaves outside posterior weight
   `1/(2-p_epsilon)≥1/2`. Conversely it proves
   `w_out≤[p/(1-p)]R` under `L_out/L_core≤R`, and hence `w_out→0` when
   `pR→0`. This is a required condition for a later radial proof, not evidence
   that the actual radial branches realize the abstract counterexample.
   `RadialPosteriorBranchGate.lean` now performs the missing pointwise radial
   test. For the real outside caustic point and the core origin at midpoint,
   it proves the exact likelihood multiplier
   `exp(-c(4+pi/kappa)/(2(1+sqrt(1-c))^2))→1` as `c→0+`. Therefore likelihood
   alone does not suppress that real outside branch. This is still not a
   positive-mass posterior theorem: upgrading the caustic point to its
   positive-mass overlap neighborhood requires a uniform local asymptotic.
4. **LC3 — tail displacement and normalized secant [explicit radial strong
   `L2` identification complete]:**
   `ConditionalExpectationTailContraction.lean` proves exact core--tail
   linearity and Banach/Hilbert `L2` contraction of the conditional tail.
   `RadialTwistTailVelocity.lean` proves
   `integral_{r^2>R} r^2 dgamma=(R+2)exp(-R/2)`, crosses from Euclidean
   `radiusSquared` to the product max norm only through the explicit norm
   bridge, and proves the raw and conditionally expected tail-displacement
   `L2` norms are `o(kappa^N)` for every `N` as `kappa -> 0+`. It then defines
   the genuine velocity-scale radial secant
   `kappa^(-1)(T_kappa-Id)1_tail`, proves the exact positive-side norm scaling,
   and proves both its raw and conditional `L2` norms remain `o(kappa^N)` for
   every `N`. The untruncated secant converges pointwise to the genuine radial
   infinitesimal field. The same file now proves the missing exact identity
   `integral_{r^2>R} r^2(r^2-4)^2 dgamma =
   (R^3-2R^2+8R+16)exp(-R/2)` and uses it to prove that the moving-tail
   normalized secant differs from the correspondingly truncated genuine
   radial infinitesimal field by `o(kappa^N)` in raw and conditional `L2` for
   every `N`. This identifies only the explicit radial family's tail secant;
   it is not a rectification-velocity, spatial-derivative, or ODE/RLF theorem.
5. **LC4 — weak endpoint [explicit radial-flow witness complete; rectification
   endpoint open]:** `GaussianRadialTwistWeakContinuity.lean` proves the
   trajectory chain rule, an integrable difference-quotient majorant, the DCT
   interchange, and both Lagrangian and stationary Eulerian weak continuity
   equations for bounded globally Lipschitz `C¹` tests. This supplies an
   inhabited weak-law atom, but it does not construct or identify the
   OU-rectification endpoint or a superposition/RLF solution for its
   conditional velocity. `EndpointODEStability.lean` now isolates the minimal
   noncircular endpoint stability atom: a vanishing common `L¹` envelope for
   the *advected* velocity error implies convergence of the Bochner endpoint
   integrals and hence of trajectories satisfying their integral equations.
   `ENDPOINT_ODE_STABILITY.md` records the moving-spike counterexample and the
   exact missing radial instantiation data. In particular, fixed-observation
   posterior convergence is not silently promoted to an advected estimate.
6. **LC5 — map endpoint:** only after uniqueness/compressibility is proved,
   identify the weak endpoint with a regular Lagrangian flow map and promote
   the derivative to `L2(gamma)`.
7. **LC6 — strict dissipation:** combine LC5 with `UGR-cand` and
   `UGR-endpoint`; only this node may claim true negative dissipation.

Each node must have a removed-hypothesis counterexample or a named external
theorem boundary. In particular, LC4 is not silently upgraded to LC5, and the
fact that a critical circle is null is not used to infer bounded density or
ODE uniqueness.

## 5. Immediate formal targets

- `GaussianRadialTwistFlow.lean` already supplies an inhabited nonlinear
  Gaussian flow, its pointwise integral equation, its `L2` velocity, the
  genuine geometric `L2` trajectory, the `L2` class of the pointwise velocity
  integral, and differentiability of the separate Bochner primitive. A direct
  dominated-secant argument proves the genuine geometric trajectory has the
  claimed two-sided strong `L2` derivative at zero;
  `GaussianRadialTwistGlobalLpFlow.lean` propagates it to every time and closes
  the pointwise-integral/Bochner-integral equality by uniqueness of primitives,
  without applying point evaluation to an `L²` class.
- `RadialTwistDissipation.lean` already proves that the straight midpoint map
  is noninjective for every nonzero amplitude.
- `GaussianMomentClosure.lean` has closed the actual Gaussian moment
  expectation identities, including the project integrals `16` and `768`.
- The next stable Lean atom is the remaining Gaussian/OU portion of the LC2
  posterior heat quotient. LC3's explicit radial moving-tail strong-`L2`
  identification is complete, but it must not be reused as an LC4/LC5
  rectification-velocity or spatial-regularity premise.
- The analytic part of LC2 and LC4--LC5 stays handwritten until its exact
  quantitative statements are stable; no abstract generator axiom is
  permitted.
