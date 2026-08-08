# M1: full-branch posterior Bayes/Fubini calibration

Status: **closed at fixed positive noise and fixed preterminal time**,
2026-08-04.  The theorem below is now compiled in
`PosteriorVelocityBayesCalibration.lean`.  It is not a joint-time theorem,
dynamic-plan construction, RLF result, or terminal statement.

## Exact fixed-parameter statement

Fix `0 < c < 1` and `0 <= t < 1`.  Let `gamma` be the planar standard Gaussian,
`X,W ~ gamma` independently, and write

\[
G(x)=(1-t)\sqrt{1-c}\,x+tT_\kappa(x),\qquad
s=(1-t)\sqrt c,
\]

so that `observation(X,W)=G(X)+sW`.  With

\[
D(z)=\int K_{s^2}(G(x),z)\,d\gamma(x),\qquad
N(z)=\int K_{s^2}(G(x),z)\frac{T_\kappa(x)-z}{1-t}\,d\gamma(x),
\]

the required Lean conclusion is only

```text
posteriorVelocity kappa c t ∘ observation kappa c t
  =ᵐ[sampleMeasure] conditionalVelocity kappa c t.
```

It is fixed-time only.  It neither supplies a jointly measurable representative
nor a dynamic plan, an RLF, or a terminal statement.

## Facts already closed

- `ouInterpolationObservation_eq_center_add_noise` gives the displayed
  centre-plus-noise identity; `conditional_displacement_eq_inv_smul` gives the
  response `(T(x)-z)/(1-t)` on the observation fibre.
- `posteriorDenominatorReal_eq_source_integral` and `posteriorNumerator` are
  the full source integrals `D` and `N`.  Their core/outside decompositions
  retain all mass; no selected inverse branch occurs.
- `posteriorDenominatorReal_pos`, finiteness, kernel positivity and the
  parameter-continuity theorem justify the pointwise quotient.
- `ScalarObservationDisintegration.map_observation_eq_withDensity_posteriorDenominator`
  is the exact scalar observation-law identity
  `law(Z)=volume.withDensity posteriorDenominator`.  Its proof first builds
  the fixed-source kernel, identifies it with the affine Gaussian noise map,
  then uses the full product-source Tonelli identity.  It retains all source
  branches.
- `map_sourceObservation_eq_compProd` identifies the *joint* latent-source /
  observation law with the source measure composed with that same kernel, and
  `posteriorResponse_integrable_compProd` transfers literal displacement
  integrability to this joint law.
- `setIntegral_displacement_eq_setIntegral_posteriorNumerator` now proves the
  vector marked identity on every measurable observation event.  Its proof
  converts the joint law to the real likelihood density and uses Bochner--
  Fubini on `posteriorNumeratorIntegrand_swap_integrable`.
- `PosteriorVelocityBayesCalibration.posteriorNumerator_integrable_volume`
  obtains global numerator integrability directly from that joint integrable
  field.  The quotient identity and scalar density then prove candidate
  integrability without using any norm bound for `conditionalVelocity`.
- `observation_candidate_ae_eq_conditionalVelocity_of_preimage_calibration`
  is instantiated by
  `posteriorVelocity_comp_observation_ae_eq_conditionalVelocity`.

`RadialTwistFullPushforwardDecomposition` is **not** an M1 law proof: it
decomposes the zero-refresh map `straightInterpolation`.  The positive-noise
centre is `ouContractedInterpolation`, so replacing the missing result with
that file would be invalid.

## Proof atoms, in dependency order

1. **Planar affine-noise kernel law — closed.**  For `s != 0`,

   \[
   (w\mapsto m+sw)_\#\gamma
   = \mathrm{volume}.\mathrm{withDensity}(z\mapsto K_{s^2}(m,z)).
   \]

   `PlanarGaussianAffineKernelDisintegration.lean` now proves this exactly,
   coordinatewise from
   `standardGaussianMeasure_eq_prod`,
   `gaussianReal_map_const_mul`, `gaussianReal_map_add_const`, and
   `Measure.map_prod_map`; prove the two density factors equal
   `additiveGaussianKernel`.  Check the `NNReal` variance coercion against
   `sq_ouPosteriorNoiseScale`.  Do not merely use the Mehler normalization
   identity: it identifies functions, not the pushforward law.

2. **Scalar and marked observation laws — closed.**
   `ScalarObservationDisintegration.lean` proves from Atom 1 and Tonelli that

   \[
   \mathbb P(Z\in A)=\int_A D(z)\,dz.
   \]

   It does so at the measure level, through
   `ouObservationKernel_comp_eq_withDensity_posteriorDenominator`, not by
   treating a kernel-function normalization as a pushforward statement.
   The vector marked identity, now proved for every Borel `A`, is

   \[
   \mathbb E[1_{Z\in A}(Y-U_c)]=\int_A N(z)\,dz.
   \]

   The implementation transports the literal response to `sourceObservation`,
   rewrites its full joint density, and applies Bochner--Fubini after proving
   joint integrability.  Every source branch, including outside/overlapping
   mass, remains in the integration measure.

3. **Candidate integrability and calibration — closed.**  The following are
   now compiled:

   \[
   \int\!\|N(z)\|\,dz<\infty,
   \qquad D(z)>0,
   \qquad D(z)\,\texttt{posteriorVelocity}(z)=N(z).
   \]

   `posteriorDenominatorReal_smul_posteriorVelocity_eq_posteriorNumerator`
   supplies the exact pointwise quotient algebra.  The scalar density turns
   its weighted candidate into the already integrable numerator, yielding
   `posteriorVelocity_comp_observation_integrable`.  On each measurable event
   the scalar density plus this quotient identity gives the numerator event
   integral, and Atom 2 gives the literal displacement event integral.  The
   generic conditional-expectation criterion therefore yields the stated
   `sampleMeasure`-a.e. equality.

## Implementation boundary

Keep the already-created affine-law module separate, and create one dedicated
calibration module rather than adding a conclusion-shaped hypothesis to an
existing file:

```text
PlanarGaussianAffineKernelDisintegration.lean
ScalarObservationDisintegration.lean
PosteriorVelocityBayesCalibration.lean
```

The first owns the affine law; the second owns scalar and marked
disintegration; the third owns quotient algebra and the final calibration.
No `sorry`, custom axiom, opaque analytic oracle, or restriction to a core
branch is permitted.  Mathlib's `ProbabilityTheory.Kernel.posterior` can
organize the abstract Bayes step, but it does not remove the obligation to
identify the exact affine Gaussian likelihood and its mixture density.

## Acceptance and stop rule

M1 is complete: `lake build
Research.NoiseSelectedRectification.PosteriorVelocityBayesCalibration` builds
the fixed-time AE equality with the full positive-noise law.  `#print axioms`
for its scalar, marked, quotient, integrability, event-calibration, and final
identification theorems lists only `propext`, `Classical.choice`, and
`Quot.sound`.  Downstream work must still not promote this fixed-time result
to a joint-time representative, dynamic plan, RLF, or terminal conclusion.
