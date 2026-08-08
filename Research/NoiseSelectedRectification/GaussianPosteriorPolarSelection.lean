import Research.NoiseSelectedRectification.GaussianPlanarMatrixODE
import Research.NoiseSelectedRectification.GaussianScheduleSelection
import Research.NoiseSelectedRectification.GaussianViscosityGenerator
import Research.NoiseSelectedRectification.GaussianMomentClosure

/-!
# Posterior-characteristic selection of the planar polar factor

This file connects three objects that were previously proved separately:

* the exact conditional-velocity matrix ODE;
* its finite-noise terminal rotation;
* persistent OU-noise selection on the planar Gaussian orbit.

The conclusion is deliberately two-sided.  Every finite positive-noise
rectification endpoint remains a nonsymmetric rotation, so it is not already
the gradient/polar representative.  Nevertheless, a persistent sequence of
these genuine ODE endpoints converges to the identity, which is the unique
symmetric (hence potential) rotation on the principal arc, while the exact
quadratic transport gap decreases at every step.

This is a finite-dimensional witness for asymptotic polar selection, not a
proof of the nonlinear or infinite-dimensional polar-factorization claim.
-/

namespace VPSP.GaussianPosteriorPolarSelection

open Filter
open MeasureTheory
open VPSP.GaussianAngle
open VPSP.GaussianPlanarMatrixODE
open VPSP.GaussianScheduleSelection
open VPSP.GaussianViscosityGenerator
open VPSP.GaussianMomentClosure
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential

noncomputable section

/-- The genuine quadratic transport cost of a planar rotation under the
normalized standard Gaussian source.  Euclidean energy is written
coordinatewise because the ambient product norm in this development is the
max norm. -/
def gaussianRotationTransportCost (theta : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ,
    (((rotate theta z).1 - z.1) ^ 2 + ((rotate theta z).2 - z.2) ^ 2) / 2
      ∂standardGaussianMeasure

/-- The named planar gap is not a surrogate: it is exactly the integrated
quadratic transport cost on the standard Gaussian rotational fibre. -/
theorem gaussianRotationTransportCost_eq_planarTransportGap (theta : ℝ) :
    gaussianRotationTransportCost theta = planarTransportGap theta := by
  have hpointwise :
      (fun z : ℝ × ℝ =>
        (((rotate theta z).1 - z.1) ^ 2 +
          ((rotate theta z).2 - z.2) ^ 2) / 2) =
      fun z => (1 - Real.cos theta) * radiusSquared z := by
    funext z
    simp only [rotate, radiusSquared]
    nlinarith [Real.sin_sq_add_cos_sq theta]
  rw [gaussianRotationTransportCost, hpointwise, integral_const_mul,
    radialMoment_one]
  unfold planarTransportGap
  ring

/-- Symmetry is the necessary linear-algebraic condition for a linear map to
be a gradient field.  Positivity, which would additionally encode convexity,
is not needed for the obstruction below. -/
def IsLinearPotentialMap (A : M2) : Prop := A.transpose = A

/-- A rotation in the open principal arc is not even a linear potential map.
Consequently it cannot be a Brenier map. -/
theorem rotationMatrix_not_linearPotential {theta : ℝ}
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    ¬ IsLinearPotentialMap (rotationMatrix theta) := by
  intro hpotential
  have hoffdiag := congrArg (fun A : M2 => A 0 1) hpotential
  have hsin : Real.sin theta = 0 := by
    have heq : Real.sin theta = -Real.sin theta := by
      simpa [IsLinearPotentialMap, rotationMatrix, planarMatrix,
        Matrix.transpose_apply] using hoffdiag
    linarith
  exact (Real.sin_pos_of_pos_of_lt_pi htheta0 hthetaPi).ne' hsin

/-- The identity is the unique potential rotation on the half-open principal
arc.  This is the exact finite-dimensional polar equilibrium statement used
by the selection theorem. -/
theorem linearPotential_rotation_eq_identity {theta : ℝ}
    (htheta0 : 0 ≤ theta) (hthetaPi : theta < Real.pi)
    (hpotential : IsLinearPotentialMap (rotationMatrix theta)) :
    rotationMatrix theta = identityMatrix := by
  have htheta : theta = 0 := by
    by_contra hne
    have hpos : 0 < theta := lt_of_le_of_ne htheta0 (Ne.symm hne)
    exact rotationMatrix_not_linearPotential hpos hthetaPi hpotential
  subst theta
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, identityMatrix, planarMatrix]

/-- The actual terminal map of one planar posterior characteristic.  The
source correlation is the physical OU value `sqrt (1-c)`. -/
def posteriorCharacteristicEndpoint (c theta : ℝ) : M2 :=
  fundamentalMatrix (radiusFromNoise c) theta 1

/-- The exact matrix ODE endpoint is the rotation by the rectified angle. -/
theorem posteriorCharacteristicEndpoint_eq_rotation (c theta : ℝ)
    (hc : 0 < c) :
    posteriorCharacteristicEndpoint c theta =
      rotationMatrix (phi (radiusFromNoise c) theta) := by
  unfold posteriorCharacteristicEndpoint
  exact fundamentalMatrix_terminal_eq_rotation_phi
    (radiusFromNoise c) theta (radiusFromNoise_nonneg c)
      (radiusFromNoise_lt_one c hc)

/-- Full source refresh is the sharp finite reset exception: it reaches the
polar identity in one ODE solve.  The nonattainment theorem below therefore
requires `c < 1`, not merely positive noise. -/
theorem full_noise_posteriorCharacteristicEndpoint_eq_identity (theta : ℝ) :
    posteriorCharacteristicEndpoint 1 theta = identityMatrix := by
  rw [posteriorCharacteristicEndpoint_eq_rotation 1 theta zero_lt_one]
  simp [rotationMatrix, identityMatrix, planarMatrix]

/-- A nontrivial finite positive-noise ODE endpoint is not the polar factor.
The obstruction is derived from the exact ODE terminal formula, rather than
from an abstract contraction surrogate. -/
theorem finite_noise_endpoint_not_linearPotential {c theta : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    ¬ IsLinearPotentialMap (posteriorCharacteristicEndpoint c theta) := by
  rw [posteriorCharacteristicEndpoint_eq_rotation c theta hc0]
  have hdomain : InDomain (radiusFromNoise c) theta :=
    ⟨radiusFromNoise_pos c hc1, radiusFromNoise_lt_one c hc0,
      htheta0, hthetaPi⟩
  exact rotationMatrix_not_linearPotential
    (phi_strict_contraction _ _ hdomain).1
    ((phi_strict_contraction _ _ hdomain).2.trans hthetaPi)

/-- The exact quadratic transport gap strictly decreases along each genuine
finite-noise posterior ODE endpoint. -/
theorem finite_noise_endpoint_strict_transport_descent {c theta : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    planarTransportGap (phi (radiusFromNoise c) theta) <
      planarTransportGap theta := by
  have hdomain : InDomain (radiusFromNoise c) theta :=
    ⟨radiusFromNoise_pos c hc1, radiusFromNoise_lt_one c hc0,
      htheta0, hthetaPi⟩
  obtain ⟨hphi0, hphiTheta⟩ := phi_strict_contraction _ _ hdomain
  have hphiPi : phi (radiusFromNoise c) theta < Real.pi :=
    hphiTheta.trans hthetaPi
  unfold planarTransportGap
  have hcos := Real.strictAntiOn_cos
    (show phi (radiusFromNoise c) theta ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨hphi0.le, hphiPi.le⟩)
    (show theta ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨htheta0.le, hthetaPi.le⟩) hphiTheta
  linarith

/-- The preceding descent is descent of the actual integrated Gaussian
transport cost, not merely of the scalar angle coordinate. -/
theorem finite_noise_endpoint_strict_actual_transport_descent {c theta : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (htheta0 : 0 < theta) (hthetaPi : theta < Real.pi) :
    gaussianRotationTransportCost (phi (radiusFromNoise c) theta) <
      gaussianRotationTransportCost theta := by
  simpa only [gaussianRotationTransportCost_eq_planarTransportGap] using
    finite_noise_endpoint_strict_transport_descent hc0 hc1 htheta0 hthetaPi

/-- The endpoint matrix used at one step of the persistent posterior
recurrence. -/
def orbitEndpointMatrix (orbit : Orbit) (step : ℕ) : M2 :=
  posteriorCharacteristicEndpoint (orbit.noise step) (orbit.state step)

theorem orbitEndpointMatrix_eq_next_rotation (orbit : Orbit) (step : ℕ) :
    orbitEndpointMatrix orbit step = rotationMatrix (orbit.state (step + 1)) := by
  rw [orbitEndpointMatrix, posteriorCharacteristicEndpoint_eq_rotation
    (orbit.noise step) (orbit.state step) (orbit.noise_pos step)]
  rw [orbit.recurrence step]

/-- No finite iterate of a positive-noise persistent orbit has already become
the polar factor.  Polar selection is genuinely asymptotic. -/
theorem orbitEndpointMatrix_not_linearPotential (orbit : Orbit) (step : ℕ) :
    ¬ IsLinearPotentialMap (orbitEndpointMatrix orbit step) := by
  rw [orbitEndpointMatrix_eq_next_rotation orbit step]
  exact rotationMatrix_not_linearPotential
    (orbit.state_pos (step + 1)) (orbit.state_lt_pi (step + 1))

/-- Every genuine posterior-characteristic step strictly lowers the exact
planar quadratic transport gap. -/
theorem orbitEndpoint_strict_transport_descent (orbit : Orbit) (step : ℕ) :
    planarTransportGap (orbit.state (step + 1)) <
      planarTransportGap (orbit.state step) := by
  rw [orbit.recurrence step]
  exact finite_noise_endpoint_strict_transport_descent
    (orbit.noise_pos step) (orbit.noise_lt_one step)
    (orbit.state_pos step) (orbit.state_lt_pi step)

/-- Continuous entrywise convergence of principal rotations at zero angle. -/
theorem rotationMatrix_tendsto_identity {l : Filter α} {theta : α → ℝ}
    (htheta : Tendsto theta l (nhds 0)) :
    Tendsto (fun a => rotationMatrix (theta a)) l (nhds identityMatrix) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  fin_cases i <;> fin_cases j
  · change Tendsto (Real.cos ∘ theta) l (nhds 1)
    simpa using (Real.continuous_cos.tendsto 0).comp htheta
  · have hsin := (Real.continuous_sin.tendsto 0).comp htheta
    simpa [rotationMatrix, identityMatrix, planarMatrix] using hsin.neg
  · change Tendsto (Real.sin ∘ theta) l (nhds 0)
    simpa using (Real.continuous_sin.tendsto 0).comp htheta
  · change Tendsto (Real.cos ∘ theta) l (nhds 1)
    simpa using (Real.continuous_cos.tendsto 0).comp htheta

/-- Persistent OU refresh makes the *actual ODE endpoint matrices* converge to
the unique potential rotation, even though no finite endpoint is itself that
polar representative. -/
theorem persistent_posterior_characteristics_select_polar_identity
    (orbit : Orbit) (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Tendsto (orbitEndpointMatrix orbit) atTop (nhds identityMatrix) ∧
      (∀ step, ¬ IsLinearPotentialMap (orbitEndpointMatrix orbit step)) ∧
      (∀ step, planarTransportGap (orbit.state (step + 1)) <
        planarTransportGap (orbit.state step)) := by
  refine ⟨?_, orbitEndpointMatrix_not_linearPotential orbit,
    orbitEndpoint_strict_transport_descent orbit⟩
  have hstate : Tendsto orbit.state atTop (nhds 0) :=
    persistent_noise_selects_zero orbit persistent
  have hshift : Tendsto (fun step => orbit.state (step + 1)) atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hstate
  exact (rotationMatrix_tendsto_identity hshift).congr'
    (Filter.Eventually.of_forall fun step =>
      (orbitEndpointMatrix_eq_next_rotation orbit step).symm)

/-- Persistent posterior characteristics drive the genuine Gaussian
quadratic transport cost to its polar minimum zero. -/
theorem persistent_posterior_characteristics_actual_cost_tendsto_zero
    (orbit : Orbit) (persistent : VPSP.HasUnboundedTailMass orbit.noise) :
    Tendsto (fun step => gaussianRotationTransportCost (orbit.state step))
      atTop (nhds 0) := by
  have hstate : Tendsto orbit.state atTop (nhds 0) :=
    persistent_noise_selects_zero orbit persistent
  have hgap : Tendsto (fun step => planarTransportGap (orbit.state step))
      atTop (nhds (planarTransportGap 0)) := by
    have hcontinuous : Continuous planarTransportGap := by
      unfold planarTransportGap
      fun_prop
    exact (hcontinuous.tendsto 0).comp hstate
  simpa [gaussianRotationTransportCost_eq_planarTransportGap,
    planarTransportGap] using hgap

end

end VPSP.GaussianPosteriorPolarSelection

#print axioms VPSP.GaussianPosteriorPolarSelection.rotationMatrix_not_linearPotential
#print axioms VPSP.GaussianPosteriorPolarSelection.gaussianRotationTransportCost_eq_planarTransportGap
#print axioms VPSP.GaussianPosteriorPolarSelection.linearPotential_rotation_eq_identity
#print axioms VPSP.GaussianPosteriorPolarSelection.full_noise_posteriorCharacteristicEndpoint_eq_identity
#print axioms VPSP.GaussianPosteriorPolarSelection.finite_noise_endpoint_not_linearPotential
#print axioms VPSP.GaussianPosteriorPolarSelection.finite_noise_endpoint_strict_transport_descent
#print axioms VPSP.GaussianPosteriorPolarSelection.finite_noise_endpoint_strict_actual_transport_descent
#print axioms VPSP.GaussianPosteriorPolarSelection.orbitEndpointMatrix_not_linearPotential
#print axioms VPSP.GaussianPosteriorPolarSelection.orbitEndpoint_strict_transport_descent
#print axioms VPSP.GaussianPosteriorPolarSelection.persistent_posterior_characteristics_select_polar_identity
#print axioms VPSP.GaussianPosteriorPolarSelection.persistent_posterior_characteristics_actual_cost_tendsto_zero
