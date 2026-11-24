import Research.NoiseSelectedRectification.N2PeriodicPerturbedProfileIsolatedAtoms20260927

/-! The actual physical residual for the non-sine perturbation. -/

namespace VPSP.N2PeriodicPerturbedPhysicalEvidence20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicPerturbedProfileIsolatedAtoms20260927
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.N2PeriodicExplicitIsolatedSecondOrderAtoms20260927
open VPSP.P1TwoVariableTubeJacobian
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def perturbedMixedForward (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * perturbedPeriodicProfile z.1, z.2 * (z.2 - 1))

def perturbedMixedEnergy (z : ℝ × ℝ) : ℝ :=
  (perturbedMixedForward z).1 ^ 2 + (perturbedMixedForward z).2 ^ 2

def perturbedAmbientLikelihood (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(perturbedMixedEnergy z) / (2 * epsilon ^ 2))

def perturbedPosteriorDensity (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  periodicGaussianPrior z * perturbedAmbientLikelihood epsilon z

def perturbedEvidence (epsilon : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, perturbedPosteriorDensity epsilon z ∂volume

theorem perturbedPeriodicProfile_eq_zero_iff (t : ℝ) :
    perturbedPeriodicProfile t = 0 ↔ Real.sin (Real.pi * t) = 0 := by
  unfold perturbedPeriodicProfile
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hs | hfactor
    · exact hs
    · have hsq := sq_nonneg (Real.sin (Real.pi * t))
      linarith
  · intro hs
    simp [hs]

theorem perturbedMixedForward_eq_zero_iff (z : ℝ × ℝ) :
    perturbedMixedForward z = (0, 0) ↔
      z.2 = 0 ∨ ∃ n : ℤ, z = periodicIsolatedPoint n := by
  have hzero : perturbedMixedForward z = (0, 0) ↔
      periodicMixedForward z = (0, 0) := by
    constructor
    · intro h
      have hf : z.2 * perturbedPeriodicProfile z.1 = 0 := by
        simpa [perturbedMixedForward] using congrArg Prod.fst h
      have hs : z.2 * Real.sin (Real.pi * z.1) = 0 := by
        rcases mul_eq_zero.mp hf with hy | hg
        · simp [hy]
        · simp [((perturbedPeriodicProfile_eq_zero_iff z.1).mp hg)]
      have hsecond : z.2 * (z.2 - 1) = 0 := by
        simpa [perturbedMixedForward] using congrArg Prod.snd h
      exact Prod.ext hs hsecond
    · intro h
      have hf : z.2 * Real.sin (Real.pi * z.1) = 0 := by
        simpa [periodicMixedForward] using congrArg Prod.fst h
      have hg : z.2 * perturbedPeriodicProfile z.1 = 0 := by
        rcases mul_eq_zero.mp hf with hy | hs
        · simp [hy]
        · simp [((perturbedPeriodicProfile_eq_zero_iff z.1).mpr hs)]
      have hsecond : z.2 * (z.2 - 1) = 0 := by
        simpa [periodicMixedForward] using congrArg Prod.snd h
      exact Prod.ext hg hsecond
  exact hzero.trans (periodicMixedForward_eq_zero_iff z)

theorem periodicMixedEnergy_le_perturbed (z : ℝ × ℝ) :
    periodicMixedEnergy z ≤ perturbedMixedEnergy z := by
  have h := perturbedPeriodicProfile_sq_ge_sine_sq z.1
  have hmul := mul_nonneg (sq_nonneg z.2) (sub_nonneg.mpr h)
  unfold periodicMixedEnergy periodicMixedForward perturbedMixedEnergy perturbedMixedForward
  nlinarith

theorem perturbedAmbientLikelihood_le_periodic {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (z : ℝ × ℝ) :
    perturbedAmbientLikelihood epsilon z ≤ periodicAmbientLikelihood epsilon z := by
  unfold perturbedAmbientLikelihood periodicAmbientLikelihood
  apply Real.exp_le_exp.mpr
  have h := periodicMixedEnergy_le_perturbed z
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right h hden.le
  calc
    -perturbedMixedEnergy z / (2 * epsilon ^ 2) =
        -(perturbedMixedEnergy z / (2 * epsilon ^ 2)) := by ring
    _ ≤ -(periodicMixedEnergy z / (2 * epsilon ^ 2)) := neg_le_neg hdiv
    _ = -periodicMixedEnergy z / (2 * epsilon ^ 2) := by ring

theorem perturbedPosteriorDensity_le_periodic {epsilon : ℝ} (hepsilon : epsilon ≠ 0)
    (z : ℝ × ℝ) :
    perturbedPosteriorDensity epsilon z ≤ periodicPosteriorDensity epsilon z := by
  unfold perturbedPosteriorDensity periodicPosteriorDensity
  exact mul_le_mul_of_nonneg_left
    (perturbedAmbientLikelihood_le_periodic hepsilon z) (periodicGaussianPrior_nonneg z)

theorem perturbedPosteriorDensity_nonneg (epsilon : ℝ) (z : ℝ × ℝ) :
    0 ≤ perturbedPosteriorDensity epsilon z := by
  unfold perturbedPosteriorDensity
  exact mul_nonneg (periodicGaussianPrior_nonneg z) (Real.exp_nonneg _)

theorem continuous_perturbedPosteriorDensity (epsilon : ℝ) :
    Continuous (perturbedPosteriorDensity epsilon) := by
  unfold perturbedPosteriorDensity periodicGaussianPrior perturbedAmbientLikelihood
    perturbedMixedEnergy perturbedMixedForward perturbedPeriodicProfile
  fun_prop

theorem integrable_perturbedPosteriorDensity (epsilon : ℝ) :
    Integrable (perturbedPosteriorDensity epsilon) volume := by
  refine integrable_periodicGaussianPrior.mono'
    (continuous_perturbedPosteriorDensity epsilon).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (perturbedPosteriorDensity_nonneg epsilon z)]
  unfold perturbedPosteriorDensity
  apply mul_le_of_le_one_right (periodicGaussianPrior_nonneg z)
  unfold perturbedAmbientLikelihood
  rw [Real.exp_le_one_iff]
  have henergy : 0 ≤ perturbedMixedEnergy z := by
    unfold perturbedMixedEnergy
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr henergy) (by positivity)

theorem perturbedPeriodicProfile_integer_shift (n : ℤ) (u : ℝ) :
    perturbedPeriodicProfile ((n : ℝ) + u) =
      ((-1 : ℝ) ^ n) * perturbedPeriodicProfile u := by
  have hsin : Real.sin (Real.pi * ((n : ℝ) + u)) =
      ((-1 : ℝ) ^ n) * Real.sin (Real.pi * u) := by
    have h := congrArg Prod.fst (periodicMixedForward_isolated_normal_form n u 0)
    simpa [periodicMixedForward, periodicIsolatedTubeCoordinate] using h
  have hsign : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : n + n = 2 * n := by ring
    rw [heven, zpow_mul]
    norm_num
  unfold perturbedPeriodicProfile
  rw [hsin]
  simp only [mul_pow, hsign, one_mul]
  ring

theorem perturbedMixedEnergy_at_isolated (n : ℤ) (u v : ℝ) :
    perturbedMixedEnergy (periodicIsolatedTubeCoordinate n (u, v)) =
      (1 + v) ^ 2 * (perturbedPeriodicProfile u ^ 2 + v ^ 2) := by
  have hsign : (((-1 : ℝ) ^ n) ^ 2) = 1 := by
    rw [pow_two, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : n + n = 2 * n := by ring
    rw [heven, zpow_mul]
    norm_num
  simp only [perturbedMixedEnergy, perturbedMixedForward,
    periodicIsolatedTubeCoordinate, perturbedPeriodicProfile_integer_shift]
  simp only [mul_pow, hsign, one_mul]
  ring

theorem perturbedScaled_energy_identity (n : ℤ) {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedMixedEnergy (periodicIsolatedTubeCoordinate n
      (epsilon * p.1, epsilon * p.2)) / epsilon ^ 2 =
      (1 + epsilon * p.2) ^ 2 *
        (((Real.pi * p.1 * Real.sinc (Real.pi * (epsilon * p.1))) *
          (1 + Real.sin (Real.pi * (epsilon * p.1)) ^ 2)) ^ 2 + p.2 ^ 2) := by
  rw [perturbedMixedEnergy_at_isolated]
  unfold perturbedPeriodicProfile
  rw [sin_eq_mul_sinc]
  field_simp

theorem perturbedScaled_posterior_identity (n : ℤ) {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedPosteriorDensity epsilon (periodicIsolatedTubeCoordinate n
      (epsilon * p.1, epsilon * p.2)) = perturbedScaledRawKernel n epsilon p := by
  unfold perturbedPosteriorDensity perturbedAmbientLikelihood perturbedScaledRawKernel
  rw [isolatedScaled_prior_identity, ← perturbedScaled_energy_identity n hepsilon p]
  congr 1
  congr 1
  ring

theorem perturbedIsolatedTube_integral_eq_scaled (n : ℤ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    (∫ x in periodicIsolatedTube n, perturbedPosteriorDensity epsilon x ∂volume) =
      epsilon ^ 2 * ∫ p : ℝ × ℝ, perturbedScaledDensity n epsilon p ∂volume := by
  have htranslation := integralOn_periodicIsolatedTubeImage_eq_comp n
    isolatedCoordinateOpenBox measurableSet_isolatedCoordinateOpenBox
    (perturbedPosteriorDensity epsilon)
  rw [isolatedTranslation_image_openBox] at htranslation
  have hrescaling := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (isolatedRescaling epsilon) (fun _ => isolatedRescalingDerivative epsilon)
    (isolatedScaledWindow epsilon) (measurableSet_isolatedScaledWindow epsilon)
    (fun p _ => (hasFDerivAt_isolatedRescaling epsilon p).hasFDerivWithinAt)
    ((isolatedRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (fun z => perturbedPosteriorDensity epsilon (periodicIsolatedTubeCoordinate n z))
  rw [isolatedRescaling_image_window (ne_of_gt hepsilon)] at hrescaling
  calc
    (∫ x in periodicIsolatedTube n, perturbedPosteriorDensity epsilon x ∂volume) =
        ∫ z in isolatedCoordinateOpenBox,
          perturbedPosteriorDensity epsilon (periodicIsolatedTubeCoordinate n z) ∂volume :=
      htranslation
    _ = ∫ p in isolatedScaledWindow epsilon,
          |(isolatedRescalingDerivative epsilon).det| *
            perturbedPosteriorDensity epsilon
              (periodicIsolatedTubeCoordinate n (isolatedRescaling epsilon p)) ∂volume :=
      hrescaling
    _ = epsilon ^ 2 * ∫ p in isolatedScaledWindow epsilon,
          perturbedScaledRawKernel n epsilon p ∂volume := by
      rw [isolatedRescalingDerivative_det, abs_of_pos (sq_pos_of_pos hepsilon),
        ← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_isolatedScaledWindow epsilon)
      intro p hp
      simp only [isolatedRescaling]
      exact congrArg (fun x : ℝ => epsilon ^ 2 * x)
        (perturbedScaled_posterior_identity n (ne_of_gt hepsilon) p)
    _ = epsilon ^ 2 * ∫ p : ℝ × ℝ, perturbedScaledDensity n epsilon p ∂volume := by
      congr 1
      unfold perturbedScaledDensity
      exact (integral_indicator (measurableSet_isolatedScaledWindow epsilon)).symm

def perturbedPhysicalIsolatedUnion : Set (ℝ × ℝ) :=
  ⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)

def perturbedPhysicalIsolatedMass (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in perturbedPhysicalIsolatedUnion, perturbedPosteriorDensity epsilon z ∂volume

theorem perturbedPhysicalIsolatedMass_eq_tsum {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    perturbedPhysicalIsolatedMass epsilon =
      epsilon ^ 2 * ∑' i : ℕ, perturbedNormalizedIsolatedMass epsilon i := by
  have hsum :
      (∫ z in perturbedPhysicalIsolatedUnion, perturbedPosteriorDensity epsilon z ∂volume) =
      ∑' i : ℕ, ∫ z in periodicIsolatedTube (periodicIsolatedIndex i),
        perturbedPosteriorDensity epsilon z ∂volume := by
    unfold perturbedPhysicalIsolatedUnion
    apply integral_iUnion
    · exact fun i => measurableSet_periodicIsolatedTube _
    · intro i j hij
      apply periodicIsolatedTube_disjoint
      intro hindices
      apply hij
      exact Equiv.intEquivNat.symm.injective hindices
    · exact (integrable_perturbedPosteriorDensity epsilon).integrableOn
  unfold perturbedPhysicalIsolatedMass
  rw [hsum]
  simp_rw [perturbedIsolatedTube_integral_eq_scaled _ hepsilon]
  rw [← tsum_mul_left]
  simp_rw [perturbedNormalizedIsolatedMass]
  rw [← tsum_mul_left]
  ring

theorem perturbedPhysicalIsolatedMass_secondOrder_tendsto :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      perturbedPhysicalIsolatedMass epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 isolatedSecondOrderTotalCoefficient) := by
  have hidentity : (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      perturbedPhysicalIsolatedMass epsilon) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => ∑' i : ℕ, perturbedNormalizedIsolatedMass epsilon i) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    change 0 < epsilon at hepsilon
    rw [perturbedPhysicalIsolatedMass_eq_tsum hepsilon]
    field_simp [ne_of_gt (sq_pos_of_pos hepsilon)]
  exact perturbedNormalizedIsolatedMass_tsum_tendsto.congr' hidentity.symm

/-- The old literal cemetery estimate transfers to the new physical model
because its energy is larger at every point. -/
theorem perturbedCemetery_mass_le {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ z in periodicTubeCemetery epsilon, perturbedPosteriorDensity epsilon z ∂volume ≤
      Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2) *
        ∫ z : ℝ × ℝ, periodicGaussianPrior z ∂volume := by
  have hset : MeasurableSet (periodicTubeCemetery epsilon) := by
    unfold periodicTubeCemetery
    exact (MeasurableSet.iUnion fun i => measurableSet_periodicTubeCell 0 i).compl
  have hle :
      (∫ z in periodicTubeCemetery epsilon, perturbedPosteriorDensity epsilon z ∂volume) ≤
      ∫ z in periodicTubeCemetery epsilon, periodicPosteriorDensity epsilon z ∂volume := by
    apply setIntegral_mono_on
      (integrable_perturbedPosteriorDensity epsilon).integrableOn
      (integrable_periodicPosteriorDensity epsilon).integrableOn hset
    intro z hz
    exact perturbedPosteriorDensity_le_periodic (ne_of_gt hepsilon) z
  exact hle.trans (periodicPosteriorDensity_cemetery_mass_le hepsilon)

theorem tendsto_inv_sq_mul_exp_neg_inv_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ * Real.exp (-a / epsilon ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hreference : Tendsto (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r))
      atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto (fun r : ℝ => r ^ (2 : ℕ) * Real.exp (-a * r ^ 2))
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun r : ℝ =>
        r ^ (2 : ℝ) * Real.exp (-a * r ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (2 : ℝ)) ha).tendsto_zero_of_tendsto hreference
    simpa using hrpow
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  convert htail using 1
  funext epsilon
  simp only [Function.comp_def]
  ring

def perturbedPhysicalCemeteryMass (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ z in periodicTubeCemetery 0, perturbedPosteriorDensity epsilon z ∂volume

theorem perturbedPhysicalCemeteryMass_secondOrder_tendsto_zero :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      perturbedPhysicalCemeteryMass epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C : ℝ := standardGaussianNormalizingConstant 2 *
    ∫ z : ℝ × ℝ, periodicGaussianPrior z ∂volume
  have htail := (tendsto_inv_sq_mul_exp_neg_inv_sq (a := (1 / 32 : ℝ))
    (by norm_num)).const_mul C
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (epsilon ^ 2)⁻¹ * perturbedPhysicalCemeteryMass epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    unfold perturbedPhysicalCemeteryMass
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg epsilon))
      (mul_nonneg (standardGaussianNormalizingConstant_pos 2).le
        (integral_nonneg fun z => perturbedPosteriorDensity_nonneg epsilon z))
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (epsilon ^ 2)⁻¹ * perturbedPhysicalCemeteryMass epsilon ≤
        C * ((epsilon ^ 2)⁻¹ * Real.exp (-(1 / 32 : ℝ) / epsilon ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    change 0 < epsilon at hepsilon
    have hbound := perturbedCemetery_mass_le hepsilon
    have hscaled := mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg epsilon))
        (standardGaussianNormalizingConstant_pos 2).le)
    simpa [periodicTubeCemetery, perturbedPhysicalCemeteryMass, C,
      mul_assoc, mul_comm, mul_left_comm] using hscaled
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using htail) hnonneg hupper

#print axioms perturbedCemetery_mass_le
#print axioms perturbedPhysicalIsolatedMass_secondOrder_tendsto

end
end VPSP.N2PeriodicPerturbedPhysicalEvidence20260927
