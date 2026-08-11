import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility

/-!
# Scale-invariant actual posterior kernel for NSR-S

Minimum-codimension selection is proved on evidence and observable numerators
after division by `epsilon ^ q`.  This file makes that rescaling an actual
`NormalizedPosteriorKernel`, while proving that it leaves the finite-noise
posterior measure unchanged for positive noise.  Consequently the N3
bounded-Lipschitz assembly theorem can consume finite positive rescaled limits
without replacing the physical posterior by a quotient proxy.

The harmless `1` branch away from positive noise exists solely because the
reusable kernel interface is total.  No small-noise assertion uses it.
-/

namespace VPSP.P2NSRSRescaledPosteriorKernel

open Filter Topology MeasureTheory Set
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility

noncomputable section

/-- The unnormalised likelihood divided by the prospective minimum-codimension
scale.  Positive scalar rescaling is kept on both numerator and evidence. -/
def rescaledTotalResidualLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (q : ℕ) (epsilon : ℝ) (x : NSRSAmbient d) : ℝ :=
  if 0 < epsilon then (epsilon ^ q)⁻¹ * residualGaussianLikelihood data epsilon x else 1

/-- The exact evidence of `rescaledTotalResidualLikelihood`. -/
def rescaledTotalResidualEvidence
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d))
    (q : ℕ) (epsilon : ℝ) : ℝ :=
  ∫ x, rescaledTotalResidualLikelihood data q epsilon x ∂mu

theorem rescaledTotalResidualEvidence_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) (epsilon : ℝ) :
    0 < rescaledTotalResidualEvidence data mu q epsilon := by
  by_cases hepsilon : 0 < epsilon
  · have hpq : 0 < (epsilon ^ q)⁻¹ := inv_pos.mpr (pow_pos hepsilon q)
    rw [show rescaledTotalResidualEvidence data mu q epsilon =
      (epsilon ^ q)⁻¹ * energyGapEvidence mu (residualEnergy data) epsilon by
        unfold rescaledTotalResidualEvidence rescaledTotalResidualLikelihood
        simp only [if_pos hepsilon]
        rw [MeasureTheory.integral_const_mul, residualGaussianLikelihood_eq_energyGapLikelihood]
        rfl]
    exact mul_pos hpq (residualEvidence_pos data hclean mu hepsilon)
  · rw [show rescaledTotalResidualEvidence data mu q epsilon = 1 by
        unfold rescaledTotalResidualEvidence rescaledTotalResidualLikelihood
        simp only [if_neg hepsilon, integral_const]
        norm_num]
    norm_num

/-- The total kernel whose positive-noise evidence has the finite scale used
by the local normal-coordinate limit. -/
def rescaledTotalResidualPosteriorKernel
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) : NormalizedPosteriorKernel mu where
  density := rescaledTotalResidualLikelihood data q
  density_measurable := by
    intro epsilon
    by_cases hepsilon : 0 < epsilon
    · have hlike : Measurable (residualGaussianLikelihood data epsilon) := by
        rw [residualGaussianLikelihood_eq_energyGapLikelihood]
        exact measurable_energyGapLikelihood (measurable_residualEnergy data hclean) epsilon
      have heq : rescaledTotalResidualLikelihood data q epsilon =
          fun x => (epsilon ^ q)⁻¹ * residualGaussianLikelihood data epsilon x := by
        funext x
        simp [rescaledTotalResidualLikelihood, hepsilon]
      rw [heq]
      exact hlike.const_mul (epsilon ^ q)⁻¹
    · have heq : rescaledTotalResidualLikelihood data q epsilon = fun _ => (1 : ℝ) := by
        funext x
        simp [rescaledTotalResidualLikelihood, hepsilon]
      rw [heq]
      exact measurable_const
  density_nonneg := by
    intro epsilon x
    by_cases hepsilon : 0 < epsilon
    · simp only [rescaledTotalResidualLikelihood, if_pos hepsilon]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hepsilon.le q)) (Real.exp_nonneg _)
    · simp [rescaledTotalResidualLikelihood, hepsilon]
  density_integrable := by
    intro epsilon
    by_cases hepsilon : 0 < epsilon
    · have hlike : Integrable (residualGaussianLikelihood data epsilon) mu := by
        rw [residualGaussianLikelihood_eq_energyGapLikelihood]
        exact integrable_energyGapLikelihood mu (measurable_residualEnergy data hclean)
          (residualEnergy_nonneg data) hepsilon
      have heq : rescaledTotalResidualLikelihood data q epsilon =
          fun x => (epsilon ^ q)⁻¹ * residualGaussianLikelihood data epsilon x := by
        funext x
        simp [rescaledTotalResidualLikelihood, hepsilon]
      rw [heq]
      exact hlike.const_mul (epsilon ^ q)⁻¹
    · have heq : rescaledTotalResidualLikelihood data q epsilon = fun _ => (1 : ℝ) := by
        funext x
        simp [rescaledTotalResidualLikelihood, hepsilon]
      rw [heq]
      exact integrable_const _
  evidence := rescaledTotalResidualEvidence data mu q
  evidence_eq_integral := by intro epsilon; rfl
  evidence_pos := rescaledTotalResidualEvidence_pos data hclean mu q

/-- On the research domain `epsilon > 0`, scale-normalising likelihood and
evidence cancels exactly.  The kernel's posterior is therefore the genuine
finite-noise NSR-S posterior, not merely weakly equivalent to it. -/
theorem rescaledTotalResidualPosteriorKernel_agrees_positive
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (rescaledTotalResidualPosteriorKernel data hclean mu q).posteriorMeasure epsilon =
      residualPosteriorMeasure data mu epsilon := by
  have hpq : (epsilon ^ q)⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr (pow_pos hepsilon q))
  have hevidence : rescaledTotalResidualEvidence data mu q epsilon =
      (epsilon ^ q)⁻¹ * energyGapEvidence mu (residualEnergy data) epsilon := by
    unfold rescaledTotalResidualEvidence rescaledTotalResidualLikelihood
    simp only [if_pos hepsilon]
    rw [MeasureTheory.integral_const_mul, residualGaussianLikelihood_eq_energyGapLikelihood]
    rfl
  unfold NormalizedPosteriorKernel.posteriorMeasure
    rescaledTotalResidualPosteriorKernel residualPosteriorMeasure residualPosteriorWeight
  simp only [rescaledTotalResidualLikelihood, if_pos hepsilon, hevidence]
  congr 2
  funext x
  congr 1
  field_simp [hpq, ne_of_gt (residualEvidence_pos data hclean mu hepsilon)]

end

end VPSP.P2NSRSRescaledPosteriorKernel

#print axioms VPSP.P2NSRSRescaledPosteriorKernel.rescaledTotalResidualEvidence_pos
#print axioms VPSP.P2NSRSRescaledPosteriorKernel.rescaledTotalResidualPosteriorKernel_agrees_positive
