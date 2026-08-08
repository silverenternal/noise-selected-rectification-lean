import Research.CommutatorSafeChannelFreezing.QFUSNonlinearTorus

/-!
# Frequency-amplitude trichotomy for nonlinear torus graphs

For the zero-winding phase

`theta_(epsilon,n)(z) = epsilon * sin(n*z)`,

the circle-valued coefficient has size controlled by `epsilon`, whereas its
Levi/Wronskian coefficient has size controlled by `epsilon*n`.  This file
formalizes that separation and three explicit sequences.  The construction is
a Fourier calibration; it does not assert a new compactness theorem.
-/

namespace QFUS

noncomputable def frequencyPhase (epsilon : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  epsilon * Real.sin ((n : ℝ) * z)

noncomputable def frequencyCircleCoefficient (epsilon : ℝ) (n : ℕ) (z : ℝ) : Vec2 :=
  (Real.cos (frequencyPhase epsilon n z), Real.sin (frequencyPhase epsilon n z))

noncomputable def frequencyCircleDerivative (epsilon : ℝ) (n : ℕ) (z : ℝ) : Vec2 :=
  (-Real.sin (frequencyPhase epsilon n z) * (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z)),
    Real.cos (frequencyPhase epsilon n z) * (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z)))

noncomputable def frequencyWronskian (epsilon : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  let coefficient := frequencyCircleCoefficient epsilon n z
  let derivative := frequencyCircleDerivative epsilon n z
  coefficient.1 * derivative.2 - coefficient.2 * derivative.1

noncomputable def frequencyCoefficientSqDistance (epsilon : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  sqNorm2 (vecSub (frequencyCircleCoefficient epsilon n z) (1, 0))

def coefficientAmplitudeSq (epsilon : ℝ) : ℝ := epsilon ^ 2

def leviAmplitudeSq (epsilon : ℝ) (n : ℕ) : ℝ :=
  (epsilon * (n : ℝ)) ^ 2

noncomputable def wavelengthNormalizedLeviSq (epsilon : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ 2 * leviAmplitudeSq epsilon n

theorem frequencyPhase_hasDerivAt (epsilon : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (frequencyPhase epsilon n)
      (epsilon * (Real.cos ((n : ℝ) * z) * (n : ℝ))) z := by
  change HasDerivAt (fun t : ℝ => epsilon * Real.sin ((n : ℝ) * t))
    (epsilon * (Real.cos ((n : ℝ) * z) * (n : ℝ))) z
  simpa only [Function.comp_apply, mul_one] using
    ((Real.hasDerivAt_sin ((n : ℝ) * z)).comp z
      ((hasDerivAt_id z).const_mul (n : ℝ))).const_mul epsilon

theorem frequencyWronskian_eq (epsilon : ℝ) (n : ℕ) (z : ℝ) :
    frequencyWronskian epsilon n z =
      epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z) := by
  rw [frequencyWronskian]
  simp only [frequencyCircleCoefficient, frequencyCircleDerivative]
  have htrig := Real.sin_sq_add_cos_sq (frequencyPhase epsilon n z)
  calc
    Real.cos (frequencyPhase epsilon n z) *
          (Real.cos (frequencyPhase epsilon n z) *
            (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z))) -
        Real.sin (frequencyPhase epsilon n z) *
          (-Real.sin (frequencyPhase epsilon n z) *
            (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z))) =
        (Real.sin (frequencyPhase epsilon n z) ^ 2 +
          Real.cos (frequencyPhase epsilon n z) ^ 2) *
            (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z)) := by ring
    _ = epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z) := by rw [htrig]; ring

theorem frequencyWronskian_sq_le_amplitude (epsilon : ℝ) (n : ℕ) (z : ℝ) :
    frequencyWronskian epsilon n z ^ 2 ≤ leviAmplitudeSq epsilon n := by
  rw [frequencyWronskian_eq]
  have hcos : Real.cos ((n : ℝ) * z) ^ 2 ≤ 1 := by
    have hlo := Real.neg_one_le_cos ((n : ℝ) * z)
    have hhi := Real.cos_le_one ((n : ℝ) * z)
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ Real.cos ((n : ℝ) * z) + 1)]
  simp only [leviAmplitudeSq]
  nlinarith [sq_nonneg (epsilon * (n : ℝ)),
    mul_self_nonneg (epsilon * (n : ℝ) * Real.cos ((n : ℝ) * z))]

theorem frequencyWronskian_sq_attains_amplitude (epsilon : ℝ) (n : ℕ) :
    frequencyWronskian epsilon n 0 ^ 2 = leviAmplitudeSq epsilon n := by
  simp [frequencyWronskian_eq, leviAmplitudeSq]

theorem frequencyCoefficientSqDistance_bound (epsilon : ℝ) (n : ℕ) (z : ℝ) :
    frequencyCoefficientSqDistance epsilon n z ≤ 2 * coefficientAmplitudeSq epsilon := by
  let phase := frequencyPhase epsilon n z
  have hcos : |Real.cos phase - 1| ≤ |phase| := by
    simpa using Real.abs_cos_sub_cos_le phase 0
  have hsin : |Real.sin phase| ≤ |phase| := Real.abs_sin_le_abs
  have hphase : |phase| ≤ |epsilon| := by
    calc
      |phase| = |epsilon| * |Real.sin ((n : ℝ) * z)| := by simp [phase, frequencyPhase, abs_mul]
      _ ≤ |epsilon| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((n : ℝ) * z)) (abs_nonneg epsilon)
      _ = |epsilon| := by ring
  have hcosSq : (Real.cos phase - 1) ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hcos
  have hsinSq : Real.sin phase ^ 2 ≤ phase ^ 2 := sq_le_sq.mpr hsin
  have hphaseSq : phase ^ 2 ≤ epsilon ^ 2 := sq_le_sq.mpr hphase
  simp only [frequencyCoefficientSqDistance, sqNorm2, vecSub,
    frequencyCircleCoefficient, sub_zero, coefficientAmplitudeSq]
  change (Real.cos phase - 1) ^ 2 + Real.sin phase ^ 2 ≤ 2 * epsilon ^ 2
  nlinarith

theorem frequencyCoefficientSqDistance_exact (epsilon : ℝ) (n : ℕ) (z : ℝ) :
    frequencyCoefficientSqDistance epsilon n z =
      2 * (1 - Real.cos (frequencyPhase epsilon n z)) := by
  have htrig := Real.sin_sq_add_cos_sq (frequencyPhase epsilon n z)
  simp only [frequencyCoefficientSqDistance, sqNorm2, vecSub,
    frequencyCircleCoefficient, sub_zero]
  nlinarith

theorem wavelength_normalization_recovers_amplitude
    (epsilon : ℝ) (n : ℕ) (hn : n ≠ 0) :
    wavelengthNormalizedLeviSq epsilon n = coefficientAmplitudeSq epsilon := by
  simp only [wavelengthNormalizedLeviSq, leviAmplitudeSq, coefficientAmplitudeSq]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

def positiveFrequency (k : ℕ) : ℕ := k + 1

noncomputable def subcriticalAmplitude (k : ℕ) : ℝ :=
  (((positiveFrequency k : ℝ))⁻¹) ^ 2

noncomputable def criticalAmplitude (k : ℕ) : ℝ :=
  ((positiveFrequency k : ℝ))⁻¹

def supercriticalFrequency (k : ℕ) : ℕ :=
  (positiveFrequency k) ^ 2

noncomputable def supercriticalAmplitude (k : ℕ) : ℝ :=
  criticalAmplitude k

theorem positiveFrequency_cast_ne_zero (k : ℕ) : (positiveFrequency k : ℝ) ≠ 0 := by
  exact_mod_cast (show positiveFrequency k ≠ 0 by simp [positiveFrequency])

theorem frequency_amplitude_trichotomy_exact (k : ℕ) :
    leviAmplitudeSq (subcriticalAmplitude k) (positiveFrequency k) =
        (((positiveFrequency k : ℝ))⁻¹) ^ 2 ∧
    leviAmplitudeSq (criticalAmplitude k) (positiveFrequency k) = 1 ∧
    leviAmplitudeSq (supercriticalAmplitude k) (supercriticalFrequency k) =
        (positiveFrequency k : ℝ) ^ 2 := by
  have hm : (positiveFrequency k : ℝ) ≠ 0 := positiveFrequency_cast_ne_zero k
  constructor
  · simp only [leviAmplitudeSq, subcriticalAmplitude]
    field_simp
  constructor
  · simp only [leviAmplitudeSq, criticalAmplitude]
    field_simp
  · simp only [leviAmplitudeSq, supercriticalAmplitude, criticalAmplitude,
      supercriticalFrequency, Nat.cast_pow]
    field_simp

theorem critical_and_supercritical_share_vanishing_correction_scale (k : ℕ) :
    coefficientAmplitudeSq (criticalAmplitude k) =
        (((positiveFrequency k : ℝ))⁻¹) ^ 2 ∧
      coefficientAmplitudeSq (supercriticalAmplitude k) =
        (((positiveFrequency k : ℝ))⁻¹) ^ 2 := by
  simp [coefficientAmplitudeSq, criticalAmplitude, supercriticalAmplitude]

theorem frequency_amplitude_regimes_separate (k : ℕ) (hk : 1 ≤ k) :
    leviAmplitudeSq (subcriticalAmplitude k) (positiveFrequency k) < 1 ∧
      leviAmplitudeSq (criticalAmplitude k) (positiveFrequency k) = 1 ∧
      1 < leviAmplitudeSq (supercriticalAmplitude k) (supercriticalFrequency k) := by
  rw [frequency_amplitude_trichotomy_exact k |>.1,
    frequency_amplitude_trichotomy_exact k |>.2.1,
    frequency_amplitude_trichotomy_exact k |>.2.2]
  have hm : 1 < (positiveFrequency k : ℝ) := by
    simp only [positiveFrequency, Nat.cast_add, Nat.cast_one]
    exact_mod_cast Nat.lt_add_one_of_le hk
  constructor
  · exact pow_lt_one₀ (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hm) two_ne_zero
  constructor
  · rfl
  · simpa using (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).2 hm

theorem critical_correction_scale_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => coefficientAmplitudeSq (criticalAmplitude k))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun k : ℕ => ((positiveFrequency k : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [positiveFrequency, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [coefficientAmplitudeSq, criticalAmplitude] using hinv.pow 2

theorem critical_levi_scale_is_nonvanishing (k : ℕ) :
    leviAmplitudeSq (criticalAmplitude k) (positiveFrequency k) = 1 :=
  (frequency_amplitude_trichotomy_exact k).2.1

#print axioms frequencyPhase_hasDerivAt
#print axioms frequencyWronskian_eq
#print axioms frequencyWronskian_sq_attains_amplitude
#print axioms frequencyCoefficientSqDistance_bound
#print axioms frequencyCoefficientSqDistance_exact
#print axioms wavelength_normalization_recovers_amplitude
#print axioms frequency_amplitude_trichotomy_exact
#print axioms frequency_amplitude_regimes_separate
#print axioms critical_correction_scale_tendsto_zero
#print axioms critical_levi_scale_is_nonvanishing

end QFUS
