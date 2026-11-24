import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# R7 posterior/candidate conditional-mixture bridge

For a positive selected root, the full physical posterior is exactly the
convex mixture of its selected-head conditional law (the candidate) and its
complement conditional law.  The complement coefficient is the literal
physical omitted-head probability already shown to vanish along critical
roots.  This is a measure-level bridge; it does not introduce a
common-reference density or claim a density `L¹` identity.
-/

namespace VPSP.R7SelectedRootPosteriorCandidateMixture20260923

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7SelectedRootConditionalCandidateTV20260923
noncomputable section

/-- A probability measure is the mixture of its two conditional laws, with
literal event masses as coefficients. -/
theorem probability_eq_mass_smul_cond_add_compl
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) :
    μ = (μ A) • μ[|A] + (μ Aᶜ) • μ[|Aᶜ] := by
  letI : IsFiniteMeasure μ := ⟨by simpa using (measure_univ_lt_top μ)⟩
  ext s hs
  change μ s = (μ A * μ[|A] s) + (μ Aᶜ * μ[|Aᶜ] s)
  rw [← mul_comm (μ[|A] s) (μ A), ← mul_comm (μ[|Aᶜ] s) (μ Aᶜ)]
  exact (cond_add_cond_compl_eq (t := s) hA μ).symm

/-- The full scalar physical posterior has the exact selected-head/complement
conditional-mixture decomposition. -/
theorem scalarPhysicalPosteriorMeasure_eq_selectedHead_candidate_mixture
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    scalarPhysicalPosteriorMeasure L beta =
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)) •
          r7SelectedRootPhysicalCandidateMeasure L beta T n +
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ) •
          (scalarPhysicalPosteriorMeasure L beta)[|(r7SelectedRootPhysicalHead T n)ᶜ] := by
  let μ := scalarPhysicalPosteriorMeasure L beta
  letI : IsProbabilityMeasure μ := ⟨scalarPhysicalPosteriorMeasure_univ L beta⟩
  rw [r7SelectedRootPhysicalCandidateMeasure_eq_scalarPhysicalPosterior_cond L beta T n hmass]
  exact probability_eq_mass_smul_cond_add_compl μ
    (r7SelectedRootPhysicalHead T n) (measurableSet_r7SelectedRootPhysicalHead T n)

/-- Every integrable observable has the corresponding exact conditional-mixture
identity.  It is stated with explicit integrability hypotheses, so it applies
to bounded observables without selecting a density reference measure. -/
theorem integral_eq_selected_conditional_mixture
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (f : Ω → E)
    (hhead : Integrable f (μ[|A]))
    (hcompl : Integrable f (μ[|Aᶜ])) :
    ∫ x, f x ∂μ =
      (μ A).toReal • (∫ x, f x ∂μ[|A]) +
      (μ Aᶜ).toReal • (∫ x, f x ∂μ[|Aᶜ]) := by
  letI : IsFiniteMeasure μ := ⟨by simpa using (measure_univ_lt_top μ)⟩
  have hmix := probability_eq_mass_smul_cond_add_compl μ A hA
  calc
    ∫ x, f x ∂μ = ∫ x, f x ∂((μ A) • μ[|A] + (μ Aᶜ) • μ[|Aᶜ]) := congrArg (fun ν => ∫ x, f x ∂ν) hmix
    _ = ∫ x, f x ∂((μ A) • μ[|A]) + ∫ x, f x ∂((μ Aᶜ) • μ[|Aᶜ]) :=
      integral_add_measure (hhead.smul_measure (measure_ne_top μ A))
        (hcompl.smul_measure (measure_ne_top μ Aᶜ))
    _ = _ := by rw [integral_smul_measure, integral_smul_measure]

/-- At positive critical root cutoffs, the mixture's selected component is
literally the separately normalized candidate. -/
theorem scalarPhysicalPosteriorMeasure_eq_critical_selectedHead_candidate_mixture
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ k, 0 ≤ T k)
    (hroot : ∀ k : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (k : ℝ) ((1 : ℝ) / 2) (T k) = 0)
    (n : ℕ) (hn : 0 < n) :
    scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2) =
      (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)) •
          r7SelectedRootPhysicalCandidateMeasure (n : ℝ) ((1 : ℝ) / 2) T n +
      (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ) •
          ProbabilityTheory.cond (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2))
            ((r7SelectedRootPhysicalHead T n)ᶜ) := by
  apply scalarPhysicalPosteriorMeasure_eq_selectedHead_candidate_mixture
  exact VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_of_nat_pos
    (n : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot hn

/-- The coefficient of the complement conditional law in the exact physical
mixture tends to zero on critical roots.  This is the directly verified
measure-level convergence control available without choosing densities. -/
theorem tendsto_critical_candidate_mixture_complement_coefficient_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      (scalarPhysicalPosteriorMeasure (n : ℝ) ((1 : ℝ) / 2)
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal) atTop (𝓝 0) :=
  tendsto_scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_zero T hT_nonneg hroot

end
end VPSP.R7SelectedRootPosteriorCandidateMixture20260923

#print axioms VPSP.R7SelectedRootPosteriorCandidateMixture20260923.probability_eq_mass_smul_cond_add_compl
#print axioms VPSP.R7SelectedRootPosteriorCandidateMixture20260923.scalarPhysicalPosteriorMeasure_eq_selectedHead_candidate_mixture
#print axioms VPSP.R7SelectedRootPosteriorCandidateMixture20260923.integral_eq_selected_conditional_mixture
#print axioms VPSP.R7SelectedRootPosteriorCandidateMixture20260923.scalarPhysicalPosteriorMeasure_eq_critical_selectedHead_candidate_mixture
#print axioms VPSP.R7SelectedRootPosteriorCandidateMixture20260923.tendsto_critical_candidate_mixture_complement_coefficient_zero
