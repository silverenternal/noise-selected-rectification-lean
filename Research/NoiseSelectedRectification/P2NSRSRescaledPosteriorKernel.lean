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

/-- Positive-noise form of the rescaled evidence.  This is an exact identity,
not an asymptotic approximation. -/
theorem rescaledTotalResidualEvidence_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    rescaledTotalResidualEvidence data mu q epsilon =
      (epsilon ^ q)⁻¹ * energyGapEvidence mu (residualEnergy data) epsilon := by
  unfold rescaledTotalResidualEvidence rescaledTotalResidualLikelihood
  simp only [if_pos hepsilon]
  rw [MeasureTheory.integral_const_mul, residualGaussianLikelihood_eq_energyGapLikelihood]
  rfl

/-- A rescaled observable numerator on the same prior and likelihood. -/
def rescaledResidualNumerator
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d))
    (q : ℕ) (test : NSRSAmbient d → ℝ) (epsilon : ℝ) : ℝ :=
  ∫ x, test x * rescaledTotalResidualLikelihood data q epsilon x ∂mu

theorem rescaledResidualNumerator_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (mu : Measure (NSRSAmbient d)) (q : ℕ) (test : NSRSAmbient d → ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    rescaledResidualNumerator data mu q test epsilon =
      (epsilon ^ q)⁻¹ *
        (∫ x, test x * residualGaussianLikelihood data epsilon x ∂mu) := by
  unfold rescaledResidualNumerator rescaledTotalResidualLikelihood
  simp only [if_pos hepsilon]
  have hpoint : (fun x : NSRSAmbient d =>
      test x * ((epsilon ^ q)⁻¹ * residualGaussianLikelihood data epsilon x)) =
      fun x => (epsilon ^ q)⁻¹ * (test x * residualGaussianLikelihood data epsilon x) := by
    funext x
    ring
  rw [hpoint, MeasureTheory.integral_const_mul]

theorem rescaledTotalResidualEvidence_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) (epsilon : ℝ) :
    0 < rescaledTotalResidualEvidence data mu q epsilon := by
  by_cases hepsilon : 0 < epsilon
  · have hpq : 0 < (epsilon ^ q)⁻¹ := inv_pos.mpr (pow_pos hepsilon q)
    rw [rescaledTotalResidualEvidence_eq data mu q hepsilon]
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
    exact rescaledTotalResidualEvidence_eq data mu q hepsilon
  unfold NormalizedPosteriorKernel.posteriorMeasure
    rescaledTotalResidualPosteriorKernel residualPosteriorMeasure residualPosteriorWeight
  simp only [rescaledTotalResidualLikelihood, if_pos hepsilon, hevidence]
  congr 2
  funext x
  congr 1
  field_simp [hpq, ne_of_gt (residualEvidence_pos data hclean mu hepsilon)]

/-- Quotient closure for the real NSR-S posterior.  If N1/N2 derive finite
rescaled evidence and bounded-Lipschitz numerator limits from the one physical
allocation, then the limit is already a statement about the true withDensity
posterior.  This theorem is deliberately agnostic about how those limits are
obtained; the geometry must still supply the fixed-slice area and one-`G_q`
tail arguments. -/
theorem residualPosteriorMeasure_boundedLipschitzConverges_of_rescaled_limits
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (q : ℕ) (limitLaw : Measure (NSRSAmbient d))
    (denominatorLimit : ℝ) (hdenominator_ne : denominatorLimit ≠ 0)
    (hdenominator : Tendsto (rescaledTotalResidualEvidence data mu q)
      (𝓝[>] (0 : ℝ)) (𝓝 denominatorLimit))
    (numeratorLimit : (NSRSAmbient d → ℝ) → ℝ)
    (hnumerator : ∀ test : NSRSAmbient d → ℝ,
      VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz test →
      Tendsto (rescaledResidualNumerator data mu q test)
        (𝓝[>] (0 : ℝ)) (𝓝 (numeratorLimit test)))
    (hlimitLaw : ∀ test : NSRSAmbient d → ℝ,
      VPSP.P1StratifiedTaggedPosteriorLaw.IsUnitBoundedLipschitz test →
      (∫ x, test x ∂limitLaw) = numeratorLimit test / denominatorLimit) :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      (fun epsilon => residualPosteriorMeasure data mu epsilon) limitLaw := by
  intro test htest
  have hquotient := (hnumerator test htest).div hdenominator hdenominator_ne
  rw [hlimitLaw test htest]
  apply hquotient.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hepsilon_pos : 0 < epsilon := hepsilon
  have hepsilon_pow_ne : epsilon ^ q ≠ 0 := ne_of_gt (pow_pos hepsilon_pos q)
  rw [integral_test_residualPosteriorMeasure_eq_normalized_numerator data hclean mu hepsilon]
  change rescaledResidualNumerator data mu q test epsilon /
      rescaledTotalResidualEvidence data mu q epsilon = _
  rw [rescaledResidualNumerator_eq data mu q test hepsilon,
    rescaledTotalResidualEvidence_eq data mu q hepsilon]
  field_simp [ne_of_gt (residualEvidence_pos data hclean mu hepsilon),
    hepsilon_pow_ne]

end

end VPSP.P2NSRSRescaledPosteriorKernel

#print axioms VPSP.P2NSRSRescaledPosteriorKernel.rescaledTotalResidualEvidence_pos
#print axioms VPSP.P2NSRSRescaledPosteriorKernel.rescaledTotalResidualPosteriorKernel_agrees_positive
#print axioms VPSP.P2NSRSRescaledPosteriorKernel.residualPosteriorMeasure_boundedLipschitzConverges_of_rescaled_limits
