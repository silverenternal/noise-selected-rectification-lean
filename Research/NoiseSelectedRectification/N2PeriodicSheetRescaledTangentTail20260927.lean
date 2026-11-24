import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionRescaledSheet

/-! Uniform tangent-tail control for the true nonlinear periodic sheet
kernel in one physical product coordinate. -/

namespace VPSP.N2PeriodicSheetRescaledTangentTail20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicMixedCodimensionRescaledSheet
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail

noncomputable section

/-- The complement of a finite physical tangent core in rescaled sheet
coordinates; it retains the entire normal coordinate. -/
def periodicSheetTangentTail (N : ℕ) : Set (ℝ × ℝ) :=
  {p | (N : ℝ) ≤ |p.1|}

theorem measurableSet_periodicSheetTangentTail (N : ℕ) :
    MeasurableSet (periodicSheetTangentTail N) := by
  change MeasurableSet ((fun p : ℝ × ℝ => |p.1|) ⁻¹' Ici (N : ℝ))
  exact measurableSet_Ici.preimage measurable_fst.abs

/-- The common integrable product Gaussian has vanishing mass outside
larger and larger physical tangent cores. -/
theorem periodicSheet_majorant_tangentTail_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ∫ p in periodicSheetTangentTail N, periodicSheetRescaledMajorant p ∂volume)
      atTop (𝓝 (0 : ℝ)) := by
  have hpoint (p : ℝ × ℝ) : Tendsto
      (fun N : ℕ => (periodicSheetTangentTail N).indicator
        periodicSheetRescaledMajorant p) atTop (𝓝 (0 : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt |p.1|
    have hevent : ∀ᶠ n : ℕ in atTop,
        (periodicSheetTangentTail n).indicator periodicSheetRescaledMajorant p = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : |p.1| < (n : ℝ) :=
        hN.trans_le (by exact_mod_cast hn)
      rw [Set.indicator_of_notMem]
      exact not_le.mpr hlt
    exact (tendsto_congr' hevent).2 tendsto_const_nhds
  have hDCT : Tendsto (fun N : ℕ => ∫ p : ℝ × ℝ,
      (periodicSheetTangentTail N).indicator periodicSheetRescaledMajorant p ∂volume)
      atTop (𝓝 (∫ _p : ℝ × ℝ, (0 : ℝ) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence periodicSheetRescaledMajorant
    · exact Filter.Eventually.of_forall fun N =>
        (integrable_periodicSheetRescaledMajorant.indicator
          (measurableSet_periodicSheetTangentTail N)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun (N : ℕ) => ae_of_all volume fun (p : ℝ × ℝ) => by
        have hnonneg : 0 ≤ periodicSheetRescaledMajorant p := by
          unfold periodicSheetRescaledMajorant
          positivity
        by_cases hp : p ∈ periodicSheetTangentTail N
        · simp [Set.indicator_of_mem hp, Real.norm_of_nonneg hnonneg]
        · simpa [Set.indicator_of_notMem hp] using hnonneg
    · exact integrable_periodicSheetRescaledMajorant
    · exact Filter.Eventually.of_forall hpoint
  simp only [integral_zero] at hDCT
  simpa only [MeasureTheory.integral_indicator
    (measurableSet_periodicSheetTangentTail _)] using hDCT

/-- A single tangent core controls every positive noise level of the actual
rescaled periodic sheet density. The result does not assert that a finite
head of canonical selected cells covers that core. -/
theorem exists_uniform_periodicSheetRescaledDensity_tangentTail
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      (∫ p in periodicSheetTangentTail N,
        periodicSheetRescaledDensity epsilon p ∂volume) < η := by
  have htail : ∀ᶠ N : ℕ in atTop,
      (∫ p in periodicSheetTangentTail N,
        periodicSheetRescaledMajorant p ∂volume) < η :=
    periodicSheet_majorant_tangentTail_tendsto_zero.eventually
      (Iio_mem_nhds hη)
  obtain ⟨N, hN⟩ := htail.exists
  refine ⟨N, fun epsilon hepsilon => ?_⟩
  have hle : (∫ p in periodicSheetTangentTail N,
        periodicSheetRescaledDensity epsilon p ∂volume) ≤
      ∫ p in periodicSheetTangentTail N,
        periodicSheetRescaledMajorant p ∂volume := by
    apply setIntegral_mono_on
      (integrable_periodicSheetRescaledDensity hepsilon).integrableOn
      integrable_periodicSheetRescaledMajorant.integrableOn
      (measurableSet_periodicSheetTangentTail N)
    intro p hp
    exact (periodicSheetRescaledDensity_le_majorant hepsilon p).2
  exact lt_of_le_of_lt hle hN

/-- The same tangent tail as an actual physical subset of the nonlinear
sheet tube. -/
def periodicSheetPhysicalTangentTail (N : ℕ) : Set (ℝ × ℝ) :=
  periodicSheetTube ∩ {x | (N : ℝ) ≤ |x.1|}

theorem periodicSheetRescaling_image_tangentTail
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (N : ℕ) :
    periodicSheetRescaling epsilon ''
      (periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N) =
        periodicSheetPhysicalTangentTail N := by
  ext x
  constructor
  · rintro ⟨p, ⟨hwindow, htail⟩, rfl⟩
    constructor
    · rw [← periodicSheetRescaling_image_window hepsilon]
      exact mem_image_of_mem _ hwindow
    · exact htail
  · rintro ⟨htube, htail⟩
    refine ⟨(x.1, x.2 / epsilon), ⟨?_, ?_⟩, ?_⟩
    · change |epsilon * (x.2 / epsilon)| ≤ 1 / 2
      rw [mul_div_cancel₀ _ hepsilon]
      exact abs_le.mpr htube.2
    · exact htail
    · apply Prod.ext
      · rfl
      · exact mul_div_cancel₀ x.2 hepsilon

/-- Exact restricted COV for the physical tangent tail. The finite-noise
likelihood and the literal half-strip indicator are both retained. -/
theorem periodicSheetPhysicalTangentTail_integral_eq_rescaled
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (N : ℕ) :
    (∫ x in periodicSheetPhysicalTangentTail N,
      periodicPosteriorDensity epsilon x ∂volume) =
      epsilon * ∫ p in periodicSheetTangentTail N,
        periodicSheetRescaledDensity epsilon p ∂volume := by
  have hwindow : MeasurableSet (periodicSheetRescaledWindow epsilon) :=
    measurableSet_periodicSheetRescaledWindow epsilon
  have hsource : MeasurableSet
      (periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N) :=
    hwindow.inter (measurableSet_periodicSheetTangentTail N)
  have hchange :=
    VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      (periodicSheetRescaling epsilon) (fun _ => periodicSheetRescalingDerivative epsilon)
      (periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N) hsource
      (fun p _ => (hasFDerivAt_periodicSheetRescaling epsilon p).hasFDerivWithinAt)
      ((periodicSheetRescaling_bijective (ne_of_gt hepsilon)).injective.injOn)
      (periodicPosteriorDensity epsilon)
  rw [periodicSheetRescaling_image_tangentTail (ne_of_gt hepsilon) N] at hchange
  calc
    (∫ x in periodicSheetPhysicalTangentTail N,
      periodicPosteriorDensity epsilon x ∂volume) =
        ∫ p in periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N,
          |(periodicSheetRescalingDerivative epsilon).det| *
            periodicPosteriorDensity epsilon (periodicSheetRescaling epsilon p) ∂volume := hchange
    _ = epsilon * ∫ p in periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N,
          periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
      calc
        _ = ∫ p in periodicSheetRescaledWindow epsilon ∩ periodicSheetTangentTail N,
            epsilon * periodicPosteriorDensity epsilon (p.1, epsilon * p.2) ∂volume := by
          apply setIntegral_congr_fun hsource
          intro p hp
          rw [periodicSheetRescalingDerivative_det, abs_of_pos hepsilon]
          rfl
        _ = _ := by rw [integral_const_mul]
    _ = epsilon * ∫ p in periodicSheetTangentTail N,
          periodicSheetRescaledDensity epsilon p ∂volume := by
      congr 1
      unfold periodicSheetRescaledDensity
      rw [setIntegral_indicator hwindow, Set.inter_comm]

/-- A noise-uniform physical tangent-occupancy tail for the true nonlinear
sheet tube. It does not claim the selected allocation's later cells lie in
this physical region. -/
theorem exists_uniform_periodicSheetPhysicalTangentTail_div_epsilon
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      (∫ x in periodicSheetPhysicalTangentTail N,
        periodicPosteriorDensity epsilon x ∂volume) / epsilon < η := by
  obtain ⟨N, hN⟩ := exists_uniform_periodicSheetRescaledDensity_tangentTail hη
  refine ⟨N, fun epsilon hepsilon => ?_⟩
  rw [periodicSheetPhysicalTangentTail_integral_eq_rescaled hepsilon N,
    mul_div_cancel_left₀ _ (ne_of_gt hepsilon)]
  exact hN epsilon hepsilon

end
end VPSP.N2PeriodicSheetRescaledTangentTail20260927

#print axioms VPSP.N2PeriodicSheetRescaledTangentTail20260927.periodicSheet_majorant_tangentTail_tendsto_zero
#print axioms VPSP.N2PeriodicSheetRescaledTangentTail20260927.exists_uniform_periodicSheetRescaledDensity_tangentTail
#print axioms VPSP.N2PeriodicSheetRescaledTangentTail20260927.periodicSheetPhysicalTangentTail_integral_eq_rescaled
#print axioms VPSP.N2PeriodicSheetRescaledTangentTail20260927.exists_uniform_periodicSheetPhysicalTangentTail_div_epsilon
