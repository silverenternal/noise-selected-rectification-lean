import Research.NoiseSelectedRectification.GaussianPosteriorPolarSelection

/-!
# Generator-to-selection boundary on the planar Gaussian slice

The planar Gaussian calculation supplies an exact finite-noise posterior ODE
endpoint and an infinitesimal zero-noise drift.  This file records the precise
connection between them, then formalizes the logical boundary that remains in
the nonlinear problem.

The positive theorem is deliberately finite dimensional: the derivative of
the **actual** one-step Gaussian transport cost is strictly negative at zero
physical noise, and the already-proved finite update has strict descent and
persistent-schedule selection.  The negative theorem is equally important:
an infinitesimal negative generator alone does not imply finite-step descent.
Thus a nonlinear generator calculation cannot replace the separate finite
update, remainder, and schedule arguments.

No global Brenier-selection or nonlinear generator identity is asserted.
-/

namespace VPSP.RadialTwistGeneratorSelectionBoundary

open Filter
open VPSP.GaussianAngle
open VPSP.GaussianPosteriorPolarSelection
open VPSP.GaussianScheduleSelection
open VPSP.GaussianViscosityGenerator

noncomputable section

/-- The transport cost of the exact one-step posterior characteristic on the
planar rotation orbit.  By the matrix-ODE certificate this is the cost of the
actual finite endpoint, expressed through its exact terminal angle. -/
def actualPosteriorEndpointCost (c theta : ℝ) : ℝ :=
  gaussianRotationTransportCost (phi (radiusFromNoise c) theta)

/-- The limiting planar endpoint is genuinely in the linear potential class.
Together with `linearPotential_rotation_eq_identity`, this identifies the
potential representative only *inside the stated principal rotation arc*;
it says nothing about a nonlinear Brenier class. -/
theorem identityMatrix_isLinearPotential :
    IsLinearPotentialMap VPSP.GaussianPlanarMatrixODE.identityMatrix := by
  unfold IsLinearPotentialMap
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VPSP.GaussianPlanarMatrixODE.identityMatrix,
      VPSP.GaussianPlanarMatrixODE.planarMatrix, Matrix.transpose_apply]

/-- The planar endpoint-cost target is zero at the limiting identity angle. -/
theorem gaussianRotationTransportCost_zero : gaussianRotationTransportCost 0 = 0 := by
  rw [gaussianRotationTransportCost_eq_planarTransportGap]
  simp [planarTransportGap]

/-- The derivative at `c = 0` of the analytic continuation of the *actual
positive-noise posterior endpoint cost* is exactly the slow-time OU generator
dissipation rate.  For physical `0 < c < 1`, the same formula is the exact
posterior-ODE endpoint cost.  The value and derivative at `c = 0` are an
analytic calibration of that finite-dimensional formula, not construction of
a zero-refresh ODE, dynamic plan, or nonlinear quotient field. -/
theorem hasDerivAt_actualPosteriorEndpointCost_zero (theta : ℝ)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    HasDerivAt (fun c : ℝ => actualPosteriorEndpointCost c theta)
      (-2 * Real.sin theta * angularViscosityRate theta) 0 := by
  have hangle : HasDerivAt (fun c : ℝ => phi (radiusFromNoise c) theta)
      (-angularViscosityRate theta) 0 :=
    hasDerivAt_phi_radius_zero theta htheta0 hthetaPi
  have hgap : HasDerivAt planarTransportGap (2 * Real.sin theta) theta := by
    unfold planarTransportGap
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.cos x)
        (Real.sin theta) theta := by
      simpa using HasDerivAt.const_sub 1 (Real.hasDerivAt_cos theta)
    change HasDerivAt (fun x : ℝ => 2 * (1 - Real.cos x))
      (2 * Real.sin theta) theta
    exact hsub.const_mul 2
  have hgapAt : HasDerivAt planarTransportGap (2 * Real.sin theta)
      (phi (radiusFromNoise 0) theta) := by
    simpa only [radiusFromNoise_zero, phi_one theta htheta0 hthetaPi] using hgap
  have hcomp := hgapAt.comp 0 hangle
  have heq : (2 * Real.sin theta) * -angularViscosityRate theta =
      -2 * Real.sin theta * angularViscosityRate theta := by
    ring
  change HasDerivAt
    (fun c : ℝ => gaussianRotationTransportCost (phi (radiusFromNoise c) theta))
    (-2 * Real.sin theta * angularViscosityRate theta) 0
  rw [show (fun c : ℝ => gaussianRotationTransportCost
      (phi (radiusFromNoise c) theta)) =
      (fun c : ℝ => planarTransportGap (phi (radiusFromNoise c) theta)) by
        funext c
        exact gaussianRotationTransportCost_eq_planarTransportGap _]
  change HasDerivAt (planarTransportGap ∘
    fun c : ℝ => phi (radiusFromNoise c) theta)
      (-2 * Real.sin theta * angularViscosityRate theta) 0
  simpa only [heq] using hcomp

/-- Away from the polar angle, the exact finite posterior endpoint has a
strictly negative first physical-noise derivative of its genuine Gaussian
quadratic transport cost. -/
theorem actualPosteriorEndpointCost_generator_deriv_lt_zero (theta : ℝ)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    -2 * Real.sin theta * angularViscosityRate theta < 0 :=
  planarTransportGap_generator_deriv_lt_zero theta htheta0 hthetaPi

/-- The planar slice has the additional finite-update theorem that a local
generator calculation cannot supply by itself: every physical noise level in
`(0,1)` lowers the actual one-step cost. -/
theorem actualPosteriorEndpointCost_strict_descent {c theta : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    actualPosteriorEndpointCost c theta < gaussianRotationTransportCost theta := by
  change gaussianRotationTransportCost (phi (radiusFromNoise c) theta) <
    gaussianRotationTransportCost theta
  exact finite_noise_endpoint_strict_actual_transport_descent hc0 hc1 htheta0 hthetaPi

/-- On a scheduled planar orbit, the cost of the actual ODE endpoint at one
step is exactly the transport cost of the next state.  This equality is the
finite-update bridge used below; it does not identify an update on a
nonlinear transport-map or law space. -/
theorem actualPosteriorEndpointCost_orbit_step_eq_next_cost
    (orbit : Orbit) (step : ℕ) :
    actualPosteriorEndpointCost (orbit.noise step) (orbit.state step) =
      gaussianRotationTransportCost (orbit.state (step + 1)) := by
  unfold actualPosteriorEndpointCost
  rw [orbit.recurrence step]

/-- Persistent physical refresh drives the cost of the **actual endpoint of
each step** to zero on the planar Gaussian orbit.  This is merely a shifted
form of the certified scalar-orbit cost convergence; it is not a law-level
zero-refresh update limit. -/
theorem persistent_actualPosteriorEndpointCost_tendsto_zero
    (orbit : Orbit) (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Tendsto
      (fun step => actualPosteriorEndpointCost (orbit.noise step) (orbit.state step))
      atTop (nhds 0) := by
  have hcost := persistent_posterior_characteristics_actual_cost_tendsto_zero
    orbit persistent
  have hshift : Tendsto
      (fun step => gaussianRotationTransportCost (orbit.state (step + 1)))
      atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hcost
  exact hshift.congr'
    (Filter.Eventually.of_forall fun step =>
      (actualPosteriorEndpointCost_orbit_step_eq_next_cost orbit step).symm)

/-- A strict first-order energy decrease does **not** imply finite-step
descent.  The two curves below have the same negative generator at zero, but
the second one rises above its starting energy at unit noise.  This is a
literal countermodel to replacing a nonlinear finite-update estimate by a
formal generator calculation. -/
def linearDissipativeEnergy (rate c : ℝ) : ℝ := 1 - rate * c

/-- A curve with the same infinitesimal generator as
`linearDissipativeEnergy`, but different finite-noise behavior. -/
def reboundEnergy (rate c : ℝ) : ℝ := 1 - rate * c + 2 * rate * c ^ 2

theorem linearDissipativeEnergy_hasDerivAt_zero (rate : ℝ) :
    HasDerivAt (fun c : ℝ => linearDissipativeEnergy rate c) (-rate) 0 := by
  unfold linearDissipativeEnergy
  simpa using HasDerivAt.const_sub 1 ((hasDerivAt_id (0 : ℝ)).const_mul rate)

theorem reboundEnergy_hasDerivAt_zero (rate : ℝ) :
    HasDerivAt (fun c : ℝ => reboundEnergy rate c) (-rate) 0 := by
  unfold reboundEnergy
  have hlinear : HasDerivAt (fun c : ℝ => rate * c) rate 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul rate
  have hquadratic : HasDerivAt (fun c : ℝ => 2 * rate * c ^ 2) 0 0 := by
    simpa [mul_assoc] using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * rate))
  change HasDerivAt ((fun c : ℝ => 1 - rate * c) +
    fun c : ℝ => 2 * rate * c ^ 2) (-rate) 0
  simpa only [add_zero] using (HasDerivAt.const_sub 1 hlinear).add hquadratic

/-- Same strictly negative generator, opposite finite behavior: at unit
noise the rebound curve is strictly above its initial energy. -/
theorem same_strict_generator_does_not_imply_unit_step_descent {rate : ℝ}
    (hrate : 0 < rate) :
    HasDerivAt (fun c : ℝ => linearDissipativeEnergy rate c) (-rate) 0 ∧
      HasDerivAt (fun c : ℝ => reboundEnergy rate c) (-rate) 0 ∧
      reboundEnergy rate 0 < reboundEnergy rate 1 := by
  refine ⟨linearDissipativeEnergy_hasDerivAt_zero rate,
    reboundEnergy_hasDerivAt_zero rate, ?_⟩
  unfold reboundEnergy
  norm_num
  linarith

/-- The complete planar certificate needs both ingredients: local generator
identification and a separately proved finite descent law.  Persistent
positive schedules then select the unique potential rotation, while no
finite iterate is already potential. -/
theorem planar_generator_finite_update_selection_certificate
    (orbit : Orbit) (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Tendsto (orbitEndpointMatrix orbit) atTop
        (nhds VPSP.GaussianPlanarMatrixODE.identityMatrix) ∧
      (∀ step, ¬ IsLinearPotentialMap (orbitEndpointMatrix orbit step)) ∧
      (∀ step, planarTransportGap (orbit.state (step + 1)) <
        planarTransportGap (orbit.state step)) :=
  persistent_posterior_characteristics_select_polar_identity orbit persistent

/-- The complete finite-dimensional M6 certificate packages the actual
endpoint-cost limit with the matrix-level selection certificate.  Its scope
is intentionally only the explicit Gaussian rotation orbit. -/
theorem planar_actual_endpoint_selection_certificate
    (orbit : Orbit) (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Tendsto
        (fun step => actualPosteriorEndpointCost (orbit.noise step) (orbit.state step))
        atTop (nhds 0) ∧
      Tendsto (orbitEndpointMatrix orbit) atTop
        (nhds VPSP.GaussianPlanarMatrixODE.identityMatrix) ∧
      (∀ step, ¬ IsLinearPotentialMap (orbitEndpointMatrix orbit step)) ∧
      (∀ step, planarTransportGap (orbit.state (step + 1)) <
        planarTransportGap (orbit.state step)) := by
  refine ⟨persistent_actualPosteriorEndpointCost_tendsto_zero orbit persistent, ?_⟩
  exact planar_generator_finite_update_selection_certificate orbit persistent

end

end VPSP.RadialTwistGeneratorSelectionBoundary

#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.hasDerivAt_actualPosteriorEndpointCost_zero
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.identityMatrix_isLinearPotential
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.gaussianRotationTransportCost_zero
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.actualPosteriorEndpointCost_strict_descent
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.actualPosteriorEndpointCost_orbit_step_eq_next_cost
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.persistent_actualPosteriorEndpointCost_tendsto_zero
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.same_strict_generator_does_not_imply_unit_step_descent
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.planar_generator_finite_update_selection_certificate
#print axioms VPSP.RadialTwistGeneratorSelectionBoundary.planar_actual_endpoint_selection_certificate
