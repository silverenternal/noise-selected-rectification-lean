import Research.NoiseSelectedRectification.R7PhysicalTargetFibreEvaluation20260923

/-!
# R7 physical omitted-tail / equation-(49) composition

This module closes the measure-theoretic bookkeeping between the literal
physical omitted tail and the real equation-(49) outer kernel.  The only
analytic premise is stated explicitly: integrability of that literal outer
kernel.  Under it, the ENNReal physical mass has a finite real representative;
then the already-proved two-sign square COV gives the equation-(49) tail
integral without dropping either branch.
-/
namespace VPSP.R7PhysicalOmittedTailEquation49Composition20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalTargetFibreEvaluation20260923
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7SelectedRootPhysicalOmittedTailSet20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
noncomputable section

/-- The literal real outer kernel of the strict physical square tail. -/
def strictTailEquation49OuterKernel (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x => if T n < x ^ 2 then
    Real.exp (-L) / Real.sqrt (2 * Real.pi) *
      (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
        (scalarLogTailPhase L beta x)
  else 0

lemma strictTailEquation49OuterKernel_nonneg (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (x : ℝ) : 0 ≤ strictTailEquation49OuterKernel L beta T n x := by
  unfold strictTailEquation49OuterKernel
  split_ifs
  · have hbase : 0 < 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hrpow : 0 < (1 + x ^ 2) ^ (-beta) := Real.rpow_pos_of_pos hbase _
    have hsoft : 0 ≤ scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) := by
      unfold scalarEquation49SoftCutoff
      positivity
    have hpref : 0 ≤ Real.exp (-L) / Real.sqrt (2 * Real.pi) := by positivity
    positivity
  · exact le_rfl

/-- With an explicit integrability certificate, the literal physical strict-tail
mass is exactly the real integral of its equation-(49) outer kernel. -/
theorem scalarPhysicalRawMeasure_strictTail_toReal_eq_integral
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hint : Integrable (strictTailEquation49OuterKernel L beta T n)) :
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalTail T n)).toReal =
      ∫ x : ℝ, strictTailEquation49OuterKernel L beta T n x := by
  rw [scalarPhysicalRawMeasure_strictTail_eq_lintegral_equation49_x]
  have hrewrite : (fun x : ℝ =>
      if T n < x ^ 2 then
        ENNReal.ofReal (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
          (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta x))
      else 0) =
      fun x => ENNReal.ofReal (strictTailEquation49OuterKernel L beta T n x) := by
    funext x
    unfold strictTailEquation49OuterKernel
    split_ifs <;> simp_all
  have hnn : 0 ≤ᵐ[volume] strictTailEquation49OuterKernel L beta T n :=
    Filter.Eventually.of_forall (strictTailEquation49OuterKernel_nonneg L beta T n)
  have hintnonneg : 0 ≤ ∫ x : ℝ, strictTailEquation49OuterKernel L beta T n x :=
    integral_nonneg (strictTailEquation49OuterKernel_nonneg L beta T n)
  rw [hrewrite, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  simp [hintnonneg]

/-- The real outer integral splits into the two nonzero square branches.  Lebesgue
measure gives the origin zero mass, so no unproved point deletion occurs. -/
theorem integral_strictTailEquation49OuterKernel_eq_twoBranches
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hint : Integrable (strictTailEquation49OuterKernel L beta T n)) :
    (∫ x : ℝ, strictTailEquation49OuterKernel L beta T n x) =
      (∫ x in Ioi (0 : ℝ), strictTailEquation49OuterKernel L beta T n x) +
        ∫ x in Iio (0 : ℝ), strictTailEquation49OuterKernel L beta T n x := by
  rw [← integral_add_compl measurableSet_Ioi hint]
  simp only [compl_Ioi]
  rw [integral_Iic_eq_integral_Iio]

/-- Under nonnegative cutoff and integrability, the literal physical omitted
head mass equals the exact equation-(49) strict-tail integral, including its
physical prefactor and both inverse-square branches. -/
theorem scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail_of_integrable
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n)
    (hint : Integrable (strictTailEquation49OuterKernel L beta T n)) :
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ).toReal =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if T n < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt t)) else 0) := by
  rw [scalarPhysicalRawMeasure_selectedRootHead_compl_eq_tail L beta T n hT]
  rw [scalarPhysicalRawMeasure_strictTail_toReal_eq_integral L beta T n hint]
  rw [integral_strictTailEquation49OuterKernel_eq_twoBranches L beta T n hint]
  have hbranch (s : Set ℝ) :
      (∫ x in s, strictTailEquation49OuterKernel L beta T n x) =
        ∫ x in s, (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          (if T n < x ^ 2 then (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta x) else 0) := by
    apply integral_congr_ae
    filter_upwards [] with x
    unfold strictTailEquation49OuterKernel
    split_ifs <;> ring
  rw [hbranch (Ioi 0), hbranch (Iio 0)]
  exact twoBranch_prefactored_equation49Kernel_strictTail_phase_x L beta (T n)

/-- The unconditional literal physical-head complement formula.  Finiteness is
proved upstream from the finite raw physical measure; this theorem supplies
that certificate to the real/ENNReal and two-branch composition. -/
theorem scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) (hT : 0 ≤ T n) :
    (scalarPhysicalRawMeasure L beta (r7SelectedRootPhysicalHead T n)ᶜ).toReal =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          (if T n < t then (1 + t) ^ (-beta) * scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt t)) else 0) := by
  apply scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail_of_integrable
    L beta T n hT
  have hsource := integrable_equation49StrictTailXIntegrand L beta T n
  refine hsource.congr ?_
  filter_upwards [] with x
  unfold strictTailEquation49OuterKernel
  split_ifs <;> ring

end
end VPSP.R7PhysicalOmittedTailEquation49Composition20260923

#print axioms VPSP.R7PhysicalOmittedTailEquation49Composition20260923.scalarPhysicalRawMeasure_strictTail_toReal_eq_integral
#print axioms VPSP.R7PhysicalOmittedTailEquation49Composition20260923.integral_strictTailEquation49OuterKernel_eq_twoBranches
#print axioms VPSP.R7PhysicalOmittedTailEquation49Composition20260923.scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail_of_integrable
#print axioms VPSP.R7PhysicalOmittedTailEquation49Composition20260923.scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail
