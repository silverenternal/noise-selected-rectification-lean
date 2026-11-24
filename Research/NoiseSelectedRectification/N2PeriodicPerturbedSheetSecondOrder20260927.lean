import Research.NoiseSelectedRectification.N2PeriodicPerturbedPhysicalEvidence20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitSheetSecondOrderAtoms20260927

/-! The perturbed sheet differs from the sine sheet by an epsilon-independent
normal-coordinate factor. -/

namespace VPSP.N2PeriodicPerturbedSheetSecondOrder20260927

open Filter MeasureTheory Set Topology
open VPSP.N2PeriodicPerturbedProfileIsolatedAtoms20260927
open VPSP.N2PeriodicPerturbedPhysicalEvidence20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1TwoVariableTubeJacobian
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

def perturbedSheetRatio (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.2 ^ 2 *
    (perturbedPeriodicProfile p.1 ^ 2 - Real.sin (Real.pi * p.1) ^ 2)) / 2)

theorem perturbedSheetRatio_nonneg_le_one (p : ℝ × ℝ) :
    0 ≤ perturbedSheetRatio p ∧ perturbedSheetRatio p ≤ 1 := by
  constructor
  · exact Real.exp_nonneg _
  · unfold perturbedSheetRatio
    rw [Real.exp_le_one_iff]
    have h := perturbedPeriodicProfile_sq_ge_sine_sq p.1
    have hprod := mul_nonneg (sq_nonneg p.2) (sub_nonneg.mpr h)
    linarith

theorem perturbedMixedEnergy_sheet_difference (s h : ℝ) :
    perturbedMixedEnergy (s, h) = periodicMixedEnergy (s, h) +
      h ^ 2 * (perturbedPeriodicProfile s ^ 2 - Real.sin (Real.pi * s) ^ 2) := by
  unfold perturbedMixedEnergy perturbedMixedForward periodicMixedEnergy
    periodicMixedForward
  ring

theorem perturbedPosteriorDensity_sheet_ratio {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedPosteriorDensity epsilon (p.1, epsilon * p.2) =
      perturbedSheetRatio p * periodicPosteriorDensity epsilon (p.1, epsilon * p.2) := by
  unfold perturbedPosteriorDensity periodicPosteriorDensity
    perturbedAmbientLikelihood periodicAmbientLikelihood perturbedSheetRatio
  rw [perturbedMixedEnergy_sheet_difference]
  have harg :
      -(periodicMixedEnergy (p.1, epsilon * p.2) +
        (epsilon * p.2) ^ 2 *
          (perturbedPeriodicProfile p.1 ^ 2 - Real.sin (Real.pi * p.1) ^ 2)) /
          (2 * epsilon ^ 2) =
      -(p.2 ^ 2 *
        (perturbedPeriodicProfile p.1 ^ 2 - Real.sin (Real.pi * p.1) ^ 2)) / 2 +
      -periodicMixedEnergy (p.1, epsilon * p.2) / (2 * epsilon ^ 2) := by
    field_simp
    ring
  rw [harg, Real.exp_add]
  ring

def perturbedSheetRescaledDensity (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (periodicSheetRescaledWindow epsilon).indicator
    (fun q => perturbedPosteriorDensity epsilon (q.1, epsilon * q.2)) p

theorem perturbedSheetRescaledDensity_eq_ratio_mul_old {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedSheetRescaledDensity epsilon p =
      perturbedSheetRatio p * periodicSheetRescaledDensity epsilon p := by
  by_cases hp : p ∈ periodicSheetRescaledWindow epsilon
  · simp [perturbedSheetRescaledDensity, periodicSheetRescaledDensity,
      Set.indicator_of_mem hp, perturbedPosteriorDensity_sheet_ratio hepsilon]
  · simp [perturbedSheetRescaledDensity, periodicSheetRescaledDensity,
      Set.indicator_of_notMem hp]

def perturbedSheetLimitDensity (p : ℝ × ℝ) : ℝ :=
  perturbedSheetRatio p * periodicSheetRescaledLimitDensity p

theorem perturbedSheetLimitDensity_explicit (p : ℝ × ℝ) :
    perturbedSheetLimitDensity p =
      Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (perturbedPeriodicProfile p.1 ^ 2 + 1)) / 2) := by
  unfold perturbedSheetLimitDensity perturbedSheetRatio periodicSheetRescaledLimitDensity
  calc
    _ = Real.exp (-(p.1 ^ 2) / 2) *
        (Real.exp (-(p.2 ^ 2 *
          (perturbedPeriodicProfile p.1 ^ 2 - Real.sin (Real.pi * p.1) ^ 2)) / 2) *
         Real.exp (-(p.2 ^ 2 * (Real.sin (Real.pi * p.1) ^ 2 + 1)) / 2)) := by ring
    _ = Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (perturbedPeriodicProfile p.1 ^ 2 + 1)) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

def perturbedSheetDifferenceQuotient (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  (perturbedSheetRescaledDensity epsilon p - perturbedSheetLimitDensity p) / epsilon

theorem perturbedSheetDifferenceQuotient_eq_ratio_mul_old {epsilon : ℝ}
    (hepsilon : epsilon ≠ 0) (p : ℝ × ℝ) :
    perturbedSheetDifferenceQuotient epsilon p =
      perturbedSheetRatio p * sheetDifferenceQuotient epsilon p := by
  rw [perturbedSheetDifferenceQuotient, perturbedSheetRescaledDensity_eq_ratio_mul_old hepsilon]
  unfold perturbedSheetLimitDensity sheetDifferenceQuotient
  ring

theorem perturbedSheetDifferenceQuotient_le_majorant {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) (p : ℝ × ℝ) :
    ‖perturbedSheetDifferenceQuotient epsilon p‖ ≤ sheetQuotientMajorant p := by
  rw [perturbedSheetDifferenceQuotient_eq_ratio_mul_old (ne_of_gt hepsilon), norm_mul]
  have hr := perturbedSheetRatio_nonneg_le_one p
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
    (sheetDifferenceQuotient_le_majorant hepsilon hepsilon_one p)

def perturbedSheetFirstVariation (p : ℝ × ℝ) : ℝ :=
  perturbedSheetLimitDensity p * p.2 ^ 3

theorem perturbedSheetFirstVariation_eq_ratio_mul_old (p : ℝ × ℝ) :
    perturbedSheetFirstVariation p = perturbedSheetRatio p * sheetFirstVariation p := by
  unfold perturbedSheetFirstVariation perturbedSheetLimitDensity sheetFirstVariation
  ring

theorem integrable_perturbedSheetFirstVariation :
    Integrable perturbedSheetFirstVariation volume := by
  refine integrable_sheetFirstVariationMajorant.mono' ?_ ?_
  · unfold perturbedSheetFirstVariation perturbedSheetLimitDensity
      perturbedSheetRatio periodicSheetRescaledLimitDensity perturbedPeriodicProfile
    fun_prop
  · exact Filter.Eventually.of_forall fun p => by
      rw [perturbedSheetFirstVariation_eq_ratio_mul_old, norm_mul]
      have hr := perturbedSheetRatio_nonneg_le_one p
      rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
        (sheetFirstVariation_le_majorant p)

theorem integral_perturbedSheetFirstVariation_eq_zero :
    (∫ p : ℝ × ℝ, perturbedSheetFirstVariation p ∂volume) = 0 := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod perturbedSheetFirstVariation (by
    simpa only [Measure.volume_eq_prod] using integrable_perturbedSheetFirstVariation)]
  have hinner : ∀ s : ℝ, (∫ u : ℝ, perturbedSheetFirstVariation (s, u) ∂volume) = 0 := by
    intro s
    unfold perturbedSheetFirstVariation
    simp_rw [perturbedSheetLimitDensity_explicit]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hnorm : (fun u : ℝ =>
        Real.exp (-(u ^ 2 * (perturbedPeriodicProfile s ^ 2 + 1)) / 2) * u ^ 3) =
        (fun u => Real.exp (-(((perturbedPeriodicProfile s ^ 2 + 1) / 2) * u ^ 2)) * u ^ 3) := by
      funext u
      congr 2
      ring
    rw [hnorm, integral_gaussian_cubic_odd_zero, mul_zero]
  simp [hinner]

theorem perturbedSheetDifferenceQuotient_tendsto (p : ℝ × ℝ) :
    Tendsto (fun epsilon : ℝ => perturbedSheetDifferenceQuotient epsilon p)
      (𝓝[>] (0 : ℝ)) (𝓝 (perturbedSheetFirstVariation p)) := by
  have h := (sheetDifferenceQuotient_tendsto p).const_mul (perturbedSheetRatio p)
  have hidentity : (fun epsilon : ℝ => perturbedSheetDifferenceQuotient epsilon p)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => perturbedSheetRatio p * sheetDifferenceQuotient epsilon p) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact perturbedSheetDifferenceQuotient_eq_ratio_mul_old (ne_of_gt hepsilon) p
  simpa only [← perturbedSheetFirstVariation_eq_ratio_mul_old] using h.congr' hidentity.symm

theorem perturbedSheetDifferenceQuotient_integral_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, perturbedSheetDifferenceQuotient epsilon p ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hDCT : Tendsto (fun epsilon : ℝ =>
      ∫ p : ℝ × ℝ, perturbedSheetDifferenceQuotient epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, perturbedSheetFirstVariation p ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence sheetQuotientMajorant
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have hpos : 0 < epsilon := hepsilon
      have hratio : Continuous perturbedSheetRatio := by
        unfold perturbedSheetRatio perturbedPeriodicProfile
        fun_prop
      have hold : AEStronglyMeasurable (sheetDifferenceQuotient epsilon) volume := by
        unfold sheetDifferenceQuotient
        exact ((integrable_periodicSheetRescaledDensity hpos).sub
          integrable_periodicSheetRescaledLimitDensity).div_const epsilon |>.aestronglyMeasurable
      have hfun : perturbedSheetDifferenceQuotient epsilon =
          fun p => perturbedSheetRatio p * sheetDifferenceQuotient epsilon p := by
        funext p
        exact perturbedSheetDifferenceQuotient_eq_ratio_mul_old (ne_of_gt hpos) p
      rw [hfun]
      exact hratio.aestronglyMeasurable.mul hold
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)]
        with epsilon hepsilon hepsilon_one
      exact Filter.Eventually.of_forall fun p =>
        perturbedSheetDifferenceQuotient_le_majorant hepsilon hepsilon_one p
    · exact integrable_sheetQuotientMajorant
    · exact Filter.Eventually.of_forall perturbedSheetDifferenceQuotient_tendsto
  simpa only [integral_perturbedSheetFirstVariation_eq_zero] using hDCT

theorem perturbedSheetTube_integral_eq_scaled {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x in periodicSheetTube, perturbedPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p : ℝ × ℝ, perturbedSheetRescaledDensity epsilon p ∂volume := by
  have hwindow : MeasurableSet (periodicSheetRescaledWindow epsilon) :=
    measurableSet_periodicSheetRescaledWindow epsilon
  have hchange := integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (periodicSheetRescaling epsilon) (fun _ => periodicSheetRescalingDerivative epsilon)
    (periodicSheetRescaledWindow epsilon) hwindow
    (fun p _ => (hasFDerivAt_periodicSheetRescaling epsilon p).hasFDerivWithinAt)
    ((periodicSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
    (perturbedPosteriorDensity epsilon)
  rw [periodicSheetRescaling_image_window (ne_of_gt hepsilon)] at hchange
  calc
    ∫ x in periodicSheetTube, perturbedPosteriorDensity epsilon x ∂volume =
        ∫ p in periodicSheetRescaledWindow epsilon,
          |(periodicSheetRescalingDerivative epsilon).det| *
            perturbedPosteriorDensity epsilon (periodicSheetRescaling epsilon p) ∂volume :=
      hchange
    _ = ∫ p in periodicSheetRescaledWindow epsilon,
          epsilon * perturbedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      apply setIntegral_congr_fun hwindow
      intro p _
      rw [periodicSheetRescalingDerivative_det, abs_of_pos hepsilon]
      rfl
    _ = epsilon * ∫ p in periodicSheetRescaledWindow epsilon,
          perturbedPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      rw [integral_const_mul]
    _ = epsilon * ∫ p : ℝ × ℝ, perturbedSheetRescaledDensity epsilon p ∂volume := by
      congr 1
      unfold perturbedSheetRescaledDensity
      symm
      exact integral_indicator hwindow

theorem integrable_perturbedSheetRescaledDensity {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (perturbedSheetRescaledDensity epsilon) volume := by
  refine (integrable_periodicSheetRescaledDensity hepsilon).mono' ?_ ?_
  · unfold perturbedSheetRescaledDensity
    have hcont : Continuous (fun p : ℝ × ℝ =>
        perturbedPosteriorDensity epsilon (p.1, epsilon * p.2)) := by
      have hmap : Continuous (fun p : ℝ × ℝ => (p.1, epsilon * p.2)) := by fun_prop
      exact (continuous_perturbedPosteriorDensity epsilon).comp hmap
    exact hcont.aestronglyMeasurable.indicator
      (measurableSet_periodicSheetRescaledWindow epsilon)
  · exact Filter.Eventually.of_forall fun p => by
      rw [perturbedSheetRescaledDensity_eq_ratio_mul_old (ne_of_gt hepsilon), norm_mul]
      have hr := perturbedSheetRatio_nonneg_le_one p
      rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
      rw [Real.norm_of_nonneg (periodicSheetRescaledDensity_le_majorant hepsilon p).1]
      exact mul_le_of_le_one_left (periodicSheetRescaledDensity_le_majorant hepsilon p).1 hr.2

theorem integrable_perturbedSheetLimitDensity :
    Integrable perturbedSheetLimitDensity volume := by
  refine integrable_periodicSheetRescaledLimitDensity.mono' ?_ ?_
  · unfold perturbedSheetLimitDensity perturbedSheetRatio
      periodicSheetRescaledLimitDensity perturbedPeriodicProfile
    fun_prop
  · exact Filter.Eventually.of_forall fun p => by
      unfold perturbedSheetLimitDensity
      rw [norm_mul]
      have hr := perturbedSheetRatio_nonneg_le_one p
      rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
      rw [Real.norm_of_nonneg (periodicSheetRescaledLimitDensity_nonneg p)]
      exact mul_le_of_le_one_left (periodicSheetRescaledLimitDensity_nonneg p) hr.2

theorem integral_perturbedSheetDifferenceQuotient_eq {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    (∫ p : ℝ × ℝ, perturbedSheetDifferenceQuotient epsilon p ∂volume) =
      ((∫ p : ℝ × ℝ, perturbedSheetRescaledDensity epsilon p ∂volume) -
        ∫ p : ℝ × ℝ, perturbedSheetLimitDensity p ∂volume) / epsilon := by
  unfold perturbedSheetDifferenceQuotient
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,
    integral_sub (integrable_perturbedSheetRescaledDensity hepsilon)
      integrable_perturbedSheetLimitDensity]

def perturbedSheetFirstOrderCoefficient : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ p : ℝ × ℝ, perturbedSheetLimitDensity p ∂volume

def perturbedPhysicalSheetMass (epsilon : ℝ) : ℝ :=
  standardGaussianNormalizingConstant 2 *
    ∫ x in periodicSheetTube, perturbedPosteriorDensity epsilon x ∂volume

theorem perturbedPhysicalSheetMass_secondOrder_remainder_tendsto_zero :
    Tendsto (fun epsilon : ℝ =>
      (perturbedPhysicalSheetMass epsilon -
        epsilon * perturbedSheetFirstOrderCoefficient) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlimit := (perturbedSheetDifferenceQuotient_integral_tendsto_zero.const_mul
    (standardGaussianNormalizingConstant 2))
  have hidentity : (fun epsilon : ℝ =>
      (perturbedPhysicalSheetMass epsilon -
        epsilon * perturbedSheetFirstOrderCoefficient) / epsilon ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon => standardGaussianNormalizingConstant 2 *
        ∫ p : ℝ × ℝ, perturbedSheetDifferenceQuotient epsilon p ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    change 0 < epsilon at hepsilon
    unfold perturbedPhysicalSheetMass perturbedSheetFirstOrderCoefficient
    rw [perturbedSheetTube_integral_eq_scaled hepsilon,
      integral_perturbedSheetDifferenceQuotient_eq hepsilon]
    field_simp [ne_of_gt hepsilon]
  simpa using hlimit.congr' hidentity.symm

#print axioms perturbedSheetDifferenceQuotient_integral_tendsto_zero
#print axioms perturbedPhysicalSheetMass_secondOrder_remainder_tendsto_zero

end
end VPSP.N2PeriodicPerturbedSheetSecondOrder20260927
