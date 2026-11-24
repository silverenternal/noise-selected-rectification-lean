import Research.NoiseSelectedRectification.R7SelectedRootPosteriorCandidateMixture20260923

/-!
# R7 bounded-observable posterior/candidate convergence

The physical posterior/candidate conditional-mixture identity yields a direct
quantitative bound for every bounded Banach-valued observable.  This is a
measure-level statement and does not assert a common-reference density `L¹`
identity.
-/

namespace VPSP.R7SelectedRootBoundedObservableConvergence20260923

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootPosteriorCandidateMixture20260923
open VPSP.R7SelectedRootConditionalCandidateTV20260923
noncomputable section

/-- For a probability measure decomposed along `A`, an observable whose two
conditional expectations are bounded by `C` differs from its `A`-conditional
expectation by at most twice `C` times the complement probability.  The two
bounds make the finite-integral requirements and the zero-complement case
explicit. -/
theorem norm_integral_sub_cond_le_two_mul_bound_mul_compl
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (f : Ω → E)
    (hhead : Integrable f (μ[|A]))
    (hcompl : Integrable f (μ[|Aᶜ]))
    (C : ℝ)
    (hu : ‖∫ x, f x ∂μ[|A]‖ ≤ C)
    (hv : ‖∫ x, f x ∂μ[|Aᶜ]‖ ≤ C) :
    ‖(∫ x, f x ∂μ) - ∫ x, f x ∂μ[|A]‖ ≤
      2 * C * (μ Aᶜ).toReal := by
  letI : IsFiniteMeasure μ := ⟨by simpa using (measure_univ_lt_top μ)⟩
  let a : ℝ := (μ A).toReal
  let b : ℝ := (μ Aᶜ).toReal
  let u : E := ∫ x, f x ∂μ[|A]
  let v : E := ∫ x, f x ∂μ[|Aᶜ]
  have hmix := integral_eq_selected_conditional_mixture μ A hA f hhead hcompl
  have hsum : μ A + μ Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, measure_univ]
  have hmass : a + b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ), hsum]
    norm_num
  rw [hmix]
  change ‖a • u + b • v - u‖ ≤ 2 * C * b
  have hrewrite : a • u + b • v - u = b • (v - u) := by
    calc
      a • u + b • v - u = a • u + b • v - (a + b) • u := by rw [hmass, one_smul]
      _ = b • (v - u) := by rw [add_smul]; module
  rw [hrewrite]
  calc
    ‖b • (v - u)‖ = b * ‖v - u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
      exact ENNReal.toReal_nonneg
    _ ≤ b * (‖v‖ + ‖u‖) := mul_le_mul_of_nonneg_left (norm_sub_le v u)
      ENNReal.toReal_nonneg
    _ ≤ b * (C + C) := mul_le_mul_of_nonneg_left (add_le_add hv hu)
      ENNReal.toReal_nonneg
    _ = 2 * C * b := by ring

/-- A uniformly bounded observable has a bounded conditional expectation
whenever the conditioning event has positive probability. -/
theorem norm_integral_cond_le_of_uniform_bound_of_pos
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (hpos : 0 < μ A) (f : Ω → E) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ[|A]‖ ≤ C := by
  letI : IsFiniteMeasure μ := ⟨by simpa using (measure_univ_lt_top μ)⟩
  have hne : μ A ≠ 0 := ne_of_gt hpos
  have htop : μ A ≠ ∞ := measure_ne_top μ A
  have hreal : (μ[|A]).real univ = 1 := by
    rw [Measure.real, cond_apply hA]
    simp only [inter_univ]
    rw [ENNReal.inv_mul_cancel hne htop]
    norm_num
  rw [show C = C * (μ[|A]).real univ by rw [hreal]; ring]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)

/-- At positive critical cutoffs, the preceding bound applies to the literal
physical posterior and its separately normalized selected-head candidate. -/
theorem norm_critical_physicalPosterior_integral_sub_candidate_le
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ k, 0 ≤ T k)
    (hroot : ∀ k : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (k : ℝ) ((1 : ℝ) / 2) (T k) = 0)
    (n : ℕ) (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (C : ℝ)
    (hhead : Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n]))
    (hcompl : Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ]))
    (hheadBound : ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n])‖ ≤ C)
    (hcomplBound : ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ])‖ ≤ C) :
    ‖(∫ x, f x ∂scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2) ) -
      ∫ x, f x ∂r7SelectedRootPhysicalCandidateMeasure (n : ℝ) ((1 : ℝ) / 2) T n‖ ≤
      2 * C * (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal := by
  let μ := scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
  letI : IsProbabilityMeasure μ := ⟨scalarPhysicalPosteriorMeasure_univ _ _⟩
  rw [r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond _ _ T n
    (VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_of_nat_pos
      (n : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot hn)]
  exact norm_integral_sub_cond_le_two_mul_bound_mul_compl μ
    (r7SelectedRootPhysicalHead T n) (measurableSet_r7SelectedRootPhysicalHead T n)
    f hhead hcompl C hheadBound hcomplBound


/-- Uniformly bounded conditional expectations yield actual Banach-valued
observable convergence from the full physical posterior to the selected-head
candidate along critical roots.  The conclusion is an expectation-norm
statement, hence its scalar specialization applies to every bounded scalar
observable for which the two conditional integral estimates are supplied. -/
theorem tendsto_norm_critical_physicalPosterior_integral_sub_candidate_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ k, 0 ≤ T k)
    (hroot : ∀ k : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (k : ℝ) ((1 : ℝ) / 2) (T k) = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (C : ℝ)
    (hdata : ∀ᶠ n : ℕ in atTop,
      Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n]) ∧
      Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ]) ∧
      ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n])‖ ≤ C ∧
      ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ])‖ ≤ C) :
    Tendsto (fun n : ℕ =>
      ‖(∫ x, f x ∂scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)) -
        ∫ x, f x ∂r7SelectedRootPhysicalCandidateMeasure (n : ℝ) ((1 : ℝ) / 2) T n‖)
      atTop (𝓝 0) := by
  have hcoef := tendsto_critical_candidate_mixture_complement_coefficient_zero T hT_nonneg hroot
  have hright : Tendsto (fun n : ℕ =>
      2 * C * (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal) atTop (𝓝 0) := by
    simpa [mul_assoc] using hcoef.const_mul (2 * C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
  · exact Filter.Eventually.of_forall fun n => norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hdata] with n hn ⟨hhead, hcompl, hheadBound, hcomplBound⟩
    exact norm_critical_physicalPosterior_integral_sub_candidate_le T hT_nonneg hroot n hn
      f C hhead hcompl hheadBound hcomplBound

/-- Scalar bounded-observable convergence is the `E = ℝ` specialization of the
Banach-valued theorem. -/
theorem tendsto_critical_physicalPosterior_scalar_observable_sub_candidate_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ k, 0 ≤ T k)
    (hroot : ∀ k : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (k : ℝ) ((1 : ℝ) / 2) (T k) = 0)
    (f : ℝ × ℝ → ℝ) (C : ℝ)
    (hdata : ∀ᶠ n : ℕ in atTop,
      Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n]) ∧
      Integrable f ((scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ]) ∧
      ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|r7SelectedRootPhysicalHead T n])‖ ≤ C ∧
      ‖(∫ x, f x ∂(scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))[|(r7SelectedRootPhysicalHead T n)ᶜ])‖ ≤ C) :
    Tendsto (fun n : ℕ =>
      |(∫ x, f x ∂scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)) -
        ∫ x, f x ∂r7SelectedRootPhysicalCandidateMeasure (n : ℝ) ((1 : ℝ) / 2) T n|)
      atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    tendsto_norm_critical_physicalPosterior_integral_sub_candidate_zero T hT_nonneg hroot f C hdata

end
end VPSP.R7SelectedRootBoundedObservableConvergence20260923

#print axioms VPSP.R7SelectedRootBoundedObservableConvergence20260923.norm_integral_sub_cond_le_two_mul_bound_mul_compl
#print axioms VPSP.R7SelectedRootBoundedObservableConvergence20260923.norm_critical_physicalPosterior_integral_sub_candidate_le
#print axioms VPSP.R7SelectedRootBoundedObservableConvergence20260923.tendsto_norm_critical_physicalPosterior_integral_sub_candidate_zero
#print axioms VPSP.R7SelectedRootBoundedObservableConvergence20260923.tendsto_critical_physicalPosterior_scalar_observable_sub_candidate_zero
#print axioms VPSP.R7SelectedRootBoundedObservableConvergence20260923.norm_integral_cond_le_of_uniform_bound_of_pos
