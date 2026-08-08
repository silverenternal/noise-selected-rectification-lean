import Research.NoiseSelectedRectification.GaussianAngle

/-!
# Infinitesimal viscosity on the planar Gaussian orbit

This file differentiates the exact smoothed-rectification angle map at zero
physical noise.  The result is the normalization condition that any proposed
OU-rectification selection flow must recover on a planar orthogonal orbit.

It does not assert existence of a non-Gaussian or infinite-dimensional
generator.
-/

namespace VPSP.GaussianViscosityGenerator

open GaussianAngle

/-- Positive angular speed of the zero-noise slow-time limit. -/
noncomputable def angularViscosityRate (θ : ℝ) : ℝ :=
  (θ - Real.sin θ * Real.cos θ) / (2 * Real.sin θ ^ 2)

/-- Quadratic transport-cost gap of a planar rotation from the identity. -/
noncomputable def planarTransportGap (θ : ℝ) : ℝ :=
  2 * (1 - Real.cos θ)

/-- State-dependent metric weight that represents the OU angular flow as a
gradient flow of the planar transport gap.  Its existence means the planar
orbit alone cannot distinguish the proposed flow from a preconditioned AHT
flow. -/
noncomputable def inducedPolarMetricWeight (θ : ℝ) : ℝ :=
  2 * Real.sin θ / angularViscosityRate θ

theorem hasDerivAt_radiusFromNoise_zero :
    HasDerivAt radiusFromNoise (-(1 / 2 : ℝ)) 0 := by
  have hinner : HasDerivAt (fun c : ℝ => 1 - c) (-1) 0 :=
    HasDerivAt.const_sub 1 (hasDerivAt_id (0 : ℝ))
  have hraw := hinner.sqrt (by norm_num)
  change HasDerivAt (fun c : ℝ => Real.sqrt (1 - c)) (-(1 / 2 : ℝ)) 0
  simpa only [sub_zero, Real.sqrt_one, mul_one, neg_div] using hraw

theorem hasDerivAt_phi_in_radius_one (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    HasDerivAt (fun r : ℝ => phi r θ)
      ((θ - Real.sin θ * Real.cos θ) / Real.sin θ ^ 2) 1 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcosIoo := cos_mem_Ioo_of_angle θ hθ0 hθpi
  have hcosNegOne : Real.cos θ ≠ -1 := ne_of_gt hcosIoo.1
  have hcosOne : Real.cos θ ≠ 1 := ne_of_lt hcosIoo.2
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have harg : HasDerivAt (fun r : ℝ => r * Real.cos θ) (Real.cos θ) 1 := by
    exact hasDerivAt_mul_const (Real.cos θ)
  have hacos : HasDerivAt (fun r : ℝ => Real.arccos (r * Real.cos θ))
      (-(Real.cos θ / Real.sin θ)) 1 := by
    have hout : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - (1 * Real.cos θ) ^ 2))) (1 * Real.cos θ) :=
      Real.hasDerivAt_arccos (by simpa using hcosNegOne) (by simpa using hcosOne)
    have hraw := hout.comp 1 harg
    have heq : -(1 / Real.sqrt (1 - (1 * Real.cos θ) ^ 2)) * Real.cos θ =
        -(Real.cos θ / Real.sin θ) := by
      rw [one_mul, hsq, Real.sqrt_sq hsin.le]
      field_simp
    change HasDerivAt (Real.arccos ∘ fun r : ℝ => r * Real.cos θ)
      (-(Real.cos θ / Real.sin θ)) 1
    simpa only [heq] using hraw
  have hradicand : HasDerivAt
      (fun r : ℝ => 1 - r ^ 2 * Real.cos θ ^ 2)
      (-2 * Real.cos θ ^ 2) 1 := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ 2) 2 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hscaled : HasDerivAt (fun r : ℝ => r ^ 2 * Real.cos θ ^ 2)
        (2 * Real.cos θ ^ 2) 1 := hpow.mul_const _
    simpa using HasDerivAt.const_sub 1 hscaled
  have hsqrt : HasDerivAt
      (fun r : ℝ => Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2))
      (-(Real.cos θ ^ 2 / Real.sin θ)) 1 := by
    have hraw := hradicand.sqrt (by simpa [one_pow, hsq] using (sq_pos_of_pos hsin).ne')
    have heq : (-2 * Real.cos θ ^ 2) / (2 * Real.sin θ) =
        -(Real.cos θ ^ 2 / Real.sin θ) := by
      field_simp
    simpa only [one_pow, one_mul, hsq, Real.sqrt_sq hsin.le, heq] using hraw
  have hnum : HasDerivAt
      (fun r : ℝ => r * Real.sin θ * Real.arccos (r * Real.cos θ))
      (Real.sin θ * θ - Real.cos θ) 1 := by
    have hlinear : HasDerivAt (fun r : ℝ => r * Real.sin θ) (Real.sin θ) 1 := by
      exact hasDerivAt_mul_const (Real.sin θ)
    have hraw := hlinear.mul hacos
    have heq : Real.sin θ * Real.arccos (1 * Real.cos θ) +
        (1 * Real.sin θ) * -(Real.cos θ / Real.sin θ) =
        Real.sin θ * θ - Real.cos θ := by
      rw [one_mul, Real.arccos_cos hθ0.le hθpi.le]
      field_simp
      ring
    change HasDerivAt
      ((fun r : ℝ => r * Real.sin θ) * fun r : ℝ => Real.arccos (r * Real.cos θ))
      (Real.sin θ * θ - Real.cos θ) 1
    rw [heq] at hraw
    simpa only [sub_eq_add_neg] using hraw
  have hden_ne : Real.sqrt (1 - (1 : ℝ) ^ 2 * Real.cos θ ^ 2) ≠ 0 := by
    simpa only [one_pow, one_mul, hsq, Real.sqrt_sq hsin.le] using hsin.ne'
  have hquotient := hnum.div hsqrt hden_ne
  have heq :
      ((Real.sin θ * θ - Real.cos θ) * Real.sin θ -
          (Real.sin θ * θ) * -(Real.cos θ ^ 2 / Real.sin θ)) /
          Real.sin θ ^ 2 =
        (θ - Real.sin θ * Real.cos θ) / Real.sin θ ^ 2 := by
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  change HasDerivAt
    ((fun r : ℝ => r * Real.sin θ * Real.arccos (r * Real.cos θ)) /
      fun r : ℝ => Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2))
    ((θ - Real.sin θ * Real.cos θ) / Real.sin θ ^ 2) 1
  simpa only [one_pow, one_mul, Real.arccos_cos hθ0.le hθpi.le,
    hsq, Real.sqrt_sq hsin.le, heq] using hquotient

/-- Exact first-order angular drift under physical OU variance `c`. -/
theorem hasDerivAt_phi_radius_zero (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    HasDerivAt (fun c : ℝ => phi (radiusFromNoise c) θ)
      (-angularViscosityRate θ) 0 := by
  have houter : HasDerivAt (fun r : ℝ => phi r θ)
      ((θ - Real.sin θ * Real.cos θ) / Real.sin θ ^ 2)
      (radiusFromNoise 0) := by
    simpa only [radiusFromNoise_zero] using hasDerivAt_phi_in_radius_one θ hθ0 hθpi
  have hcompose := houter.comp 0 hasDerivAt_radiusFromNoise_zero
  change HasDerivAt ((fun r : ℝ => phi r θ) ∘ radiusFromNoise)
    (-angularViscosityRate θ) 0
  have heq :
      ((θ - Real.sin θ * Real.cos θ) / Real.sin θ ^ 2) * (-(1 / 2 : ℝ)) =
        -angularViscosityRate θ := by
    simp only [angularViscosityRate]
    ring
  simpa only [heq] using hcompose

theorem angularViscosityRate_pos (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < angularViscosityRate θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hnum : 0 < θ - Real.sin θ * Real.cos θ := by
    have hbound := Real.sin_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hθ0)
    rw [Real.sin_two_mul] at hbound
    nlinarith
  rw [angularViscosityRate]
  positivity

/-- The exact slow-time generator strictly dissipates planar quadratic
transport cost away from the Brenier angle. -/
theorem planarTransportGap_generator_negative (θ : ℝ)
    : HasDerivAt (fun τ : ℝ => planarTransportGap (θ - τ * angularViscosityRate θ))
      (-2 * Real.sin θ * angularViscosityRate θ) 0 := by
  have hinner : HasDerivAt (fun τ : ℝ => θ - τ * angularViscosityRate θ)
      (-angularViscosityRate θ) 0 := by
    have hscaled : HasDerivAt (fun τ : ℝ => τ * angularViscosityRate θ)
        (angularViscosityRate θ) 0 := hasDerivAt_mul_const _
    simpa using HasDerivAt.const_sub θ hscaled
  have houter : HasDerivAt planarTransportGap (2 * Real.sin θ) θ := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin θ) θ := by
      simpa using HasDerivAt.const_sub 1 (Real.hasDerivAt_cos θ)
    change HasDerivAt (fun x : ℝ => 2 * (1 - Real.cos x)) (2 * Real.sin θ) θ
    exact hsub.const_mul 2
  have houterAt : HasDerivAt planarTransportGap (2 * Real.sin θ)
      (θ - 0 * angularViscosityRate θ) := by simpa using houter
  change HasDerivAt
    (planarTransportGap ∘ fun τ : ℝ => θ - τ * angularViscosityRate θ)
    (-2 * Real.sin θ * angularViscosityRate θ) 0
  have heq : 2 * Real.sin θ * -angularViscosityRate θ =
      -2 * Real.sin θ * angularViscosityRate θ := by ring
  simpa only [heq] using houterAt.comp 0 hinner

theorem planarTransportGap_generator_deriv_lt_zero (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    -2 * Real.sin θ * angularViscosityRate θ < 0 := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hrate := angularViscosityRate_pos θ hθ0 hθpi
  nlinarith

theorem inducedPolarMetricWeight_pos (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < inducedPolarMetricWeight θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hrate := angularViscosityRate_pos θ hθ0 hθpi
  rw [inducedPolarMetricWeight]
  positivity

/-- Exact state-dependent gradient-flow identity on the planar orbit:
`metric weight × OU speed = derivative of the cost gap`. -/
theorem inducedPolarMetricWeight_mul_rate (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    inducedPolarMetricWeight θ * angularViscosityRate θ = 2 * Real.sin θ := by
  have hrate : angularViscosityRate θ ≠ 0 :=
    ne_of_gt (angularViscosityRate_pos θ hθ0 hθpi)
  rw [inducedPolarMetricWeight]
  exact div_mul_cancel₀ (2 * Real.sin θ) hrate

@[simp] theorem angularViscosityRate_pi_div_two :
    angularViscosityRate (Real.pi / 2) = Real.pi / 4 := by
  rw [angularViscosityRate, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

@[simp] theorem angularViscosityRate_pi_div_four :
    angularViscosityRate (Real.pi / 4) = Real.pi / 4 - 1 / 2 := by
  rw [angularViscosityRate, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have hproduct : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [hsqrt]
  have hdenominator : 2 * (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) := by
    nlinarith [hsqrt]
  rw [hproduct, hdenominator, div_one]

/-- The OU angular generator is not the ambient constrained-gradient angular
field after calibrating a constant time change at `pi/2`: that calibration
would predict `(pi/4) * sin θ`, and it already fails strictly at `pi/4`. -/
theorem no_constant_aht_calibration_at_pi_div_four :
    angularViscosityRate (Real.pi / 4) <
      (Real.pi / 4) * Real.sin (Real.pi / 4) := by
  rw [angularViscosityRate_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpipos : 0 < Real.pi := Real.pi_pos
  nlinarith [mul_pos hpipos (sub_pos.mpr hsqrt)]

end VPSP.GaussianViscosityGenerator

#print axioms VPSP.GaussianViscosityGenerator.hasDerivAt_radiusFromNoise_zero
#print axioms VPSP.GaussianViscosityGenerator.hasDerivAt_phi_in_radius_one
#print axioms VPSP.GaussianViscosityGenerator.hasDerivAt_phi_radius_zero
#print axioms VPSP.GaussianViscosityGenerator.angularViscosityRate_pos
#print axioms VPSP.GaussianViscosityGenerator.planarTransportGap_generator_negative
#print axioms VPSP.GaussianViscosityGenerator.inducedPolarMetricWeight_mul_rate
#print axioms VPSP.GaussianViscosityGenerator.no_constant_aht_calibration_at_pi_div_four
