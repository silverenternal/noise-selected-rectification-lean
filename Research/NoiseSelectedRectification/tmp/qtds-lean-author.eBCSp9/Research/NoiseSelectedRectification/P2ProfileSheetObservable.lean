import Research.NoiseSelectedRectification.P2ProfileSheetChangeOfVariables

/-!
# Nonperiodic selected-sheet observable numerator

This module retains a bounded continuous ambient observable through the same
physical sheet rescaling used for evidence.  The result is an unnormalised
selected-sheet numerator limit; global posterior normalization is deliberately
left to the final profile assembly.
-/

namespace VPSP.P2ProfileSheetObservable

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetChangeOfVariables
open VPSP.P2UniformlySeparatedSheetRescaling

noncomputable section

def profileAmbientObservableRescaledDensity (profile : UniformlySeparatedSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (epsilon : ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, epsilon * p.2) * profileSheetRescaledDensity profile epsilon p

def profileAmbientObservableLimitDensity (profile : UniformlySeparatedSimpleRootProfile)
    (test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  test (p.1, 0) * profileSheetRescaledLimitDensity profile p

theorem integrable_profileAmbientObservableRescaledDensity
    (profile : UniformlySeparatedSimpleRootProfile) {epsilon bound : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) (hcontinuous : Continuous test)
    (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (profileAmbientObservableRescaledDensity profile test epsilon) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have htest : Continuous (fun p : ℝ × ℝ => test (p.1, epsilon * p.2)) := by
    apply hcontinuous.comp
    fun_prop
  have hmeas : AEStronglyMeasurable
      (profileAmbientObservableRescaledDensity profile test epsilon) volume := by
    unfold profileAmbientObservableRescaledDensity
    exact htest.aestronglyMeasurable.mul
      (((continuous_profileDensity profile epsilon).comp (by
        unfold sheetRescaling
        fun_prop)).aestronglyMeasurable.indicator
        (measurableSet_profileSheetRescaledWindow epsilon))
  refine (integrable_profileSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold profileAmbientObservableRescaledDensity
  rw [norm_mul, Real.norm_of_nonneg
    (profileSheetRescaledDensity_nonneg profile epsilon p)]
  exact mul_le_mul (hbound (p.1, epsilon * p.2))
    (profileSheetRescaledDensity_le_majorant profile hepsilon p)
    (profileSheetRescaledDensity_nonneg profile epsilon p) hbound_nonneg

theorem integrable_profileAmbientObservableLimitDensity
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Integrable (profileAmbientObservableLimitDensity profile test) volume := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  have hmeas : AEStronglyMeasurable
      (profileAmbientObservableLimitDensity profile test) volume := by
    unfold profileAmbientObservableLimitDensity
    have hcoordinate : Continuous (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) := by fun_prop
    exact ((hcontinuous.comp hcoordinate).mul
      (continuous_profileSheetRescaledLimitDensity profile)).aestronglyMeasurable
  refine (integrable_profileSheetRescaledMajorant.const_mul bound).mono' hmeas ?_
  filter_upwards with p
  unfold profileAmbientObservableLimitDensity
  rw [norm_mul, Real.norm_of_nonneg (profileSheetRescaledLimitDensity_nonneg profile p)]
  exact mul_le_mul (hbound (p.1, 0))
    (profileSheetRescaledLimitDensity_le_majorant profile p)
    (profileSheetRescaledLimitDensity_nonneg profile p) hbound_nonneg

/-- Dominated convergence with the physical observable retained through the
selected-sheet normal rescaling. -/
theorem profileAmbientObservableRescaledDensity_integral_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => ∫ p : ℝ × ℝ,
      profileAmbientObservableRescaledDensity profile test epsilon p ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  have hbound_nonneg : 0 ≤ bound := le_trans (norm_nonneg _) (hbound (0, 0))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => bound * profileSheetRescaledMajorant p)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact (integrable_profileAmbientObservableRescaledDensity profile hepsilon
      test hcontinuous hbound).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact Filter.Eventually.of_forall fun p => by
      unfold profileAmbientObservableRescaledDensity
      rw [norm_mul, Real.norm_of_nonneg
        (profileSheetRescaledDensity_nonneg profile epsilon p)]
      exact mul_le_mul (hbound (p.1, epsilon * p.2))
        (profileSheetRescaledDensity_le_majorant profile hepsilon p)
        (profileSheetRescaledDensity_nonneg profile epsilon p) hbound_nonneg
  · exact integrable_profileSheetRescaledMajorant.const_mul bound
  · exact Filter.Eventually.of_forall fun p => by
      have htest : Tendsto (fun epsilon : ℝ => test (p.1, epsilon * p.2))
          (𝓝[>] (0 : ℝ)) (𝓝 (test (p.1, 0))) := by
        have hcoordinate : ContinuousAt (fun epsilon : ℝ => (p.1, epsilon * p.2)) 0 := by fun_prop
        convert (hcontinuous.continuousAt.comp hcoordinate).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left) using 1 <;>
          simp [Function.comp_def]
      simpa [profileAmbientObservableRescaledDensity,
        profileAmbientObservableLimitDensity] using
        htest.mul (profileSheetRescaledDensity_tendsto profile p)

/-- Exact physical set-integral identity for the selected-sheet observable.
The closed strip is precisely the image of the DCT window. -/
theorem closedProfileSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled
    (profile : UniformlySeparatedSimpleRootProfile) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (test : ℝ × ℝ → ℝ) :
    (∫ z in closedProfileSheetTube, test z * profileDensity profile epsilon z ∂volume) =
      epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
  have hwindow : MeasurableSet (profileSheetRescaledWindow epsilon) :=
    measurableSet_profileSheetRescaledWindow epsilon
  have hchange := integralOn_image_sheetRescaling_eq hepsilon
    (profileSheetRescaledWindow epsilon) hwindow
    (fun z => test z * profileDensity profile epsilon z)
  rw [sheetRescaling_image_rescaledWindow (ne_of_gt hepsilon)] at hchange
  calc
    ∫ z in closedProfileSheetTube, test z * profileDensity profile epsilon z ∂volume =
      epsilon * ∫ p in profileSheetRescaledWindow epsilon,
        test (sheetRescaling epsilon p) * profileDensity profile epsilon (sheetRescaling epsilon p) ∂volume := hchange
    _ = epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
      congr 1
      unfold profileAmbientObservableRescaledDensity profileSheetRescaledDensity
      rw [← MeasureTheory.integral_indicator hwindow]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ profileSheetRescaledWindow epsilon
      · simp [Set.indicator_of_mem hp, sheetRescaling]
      · simp [Set.indicator_of_notMem hp]

theorem inv_mul_closedProfileSheetTube_ambientObservable_numerator_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z in closedProfileSheetTube, test z * profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  have hsheet := profileAmbientObservableRescaledDensity_integral_tendsto
    profile test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hsheet
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  rw [closedProfileSheetTube_ambientObservable_integral_eq_epsilon_mul_rescaled
    profile hepsilon_pos test]
  symm
  calc
    epsilon⁻¹ * (epsilon * ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume) =
        (epsilon⁻¹ * epsilon) * ∫ p : ℝ × ℝ,
          profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by ring
    _ = ∫ p : ℝ × ℝ,
        profileAmbientObservableRescaledDensity profile test epsilon p ∂volume := by
      rw [inv_mul_cancel₀ (ne_of_gt hepsilon_pos), one_mul]

end

end VPSP.P2ProfileSheetObservable

#print axioms VPSP.P2ProfileSheetObservable.profileAmbientObservableRescaledDensity_integral_tendsto
#print axioms VPSP.P2ProfileSheetObservable.inv_mul_closedProfileSheetTube_ambientObservable_numerator_tendsto
