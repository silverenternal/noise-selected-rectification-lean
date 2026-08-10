import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor
import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw

/-!
# Gaussian-prior compatibility for NSR-S posterior selection

The exact promoted-allocation reassembly is valid for every probability
prior.  The one intrinsic `G_q` field, however, contains the ambient Gaussian
weight.  Consequently its Hausdorff/coarea estimate can control the *actual*
cell likelihood only after the ambient prior has been identified with a
Gaussian-weighted Lebesgue density (or after a proved domination by one).

This file records that interface at the measure level.  It deliberately does
not put a prior into `NSRSFibreSkeleton`: the skeleton remains F-side
geometry.  Nor does it assert that the unnormalised Gaussian weight is a
probability measure in every dimension.  A concrete model must provide its
normalising constant and prove `IsProbabilityMeasure`; the theorem below then
gives the exact change-of-measure identity used by N1/N2.
-/

namespace VPSP.P2NSRSGaussianPriorCompatibility

open Filter MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- A posterior-side hypothesis connecting the actual ambient prior to the
Gaussian factor already present in the intrinsic NSR-S complexity.  This is a
theorem-layer interface, not an F-side field and not a replacement for the
normal Hausdorff calculation. -/
structure GaussianPriorCompatibility
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d)) where
  normalizingConstant : ℝ
  normalizingConstant_pos : 0 < normalizingConstant
  prior_eq_gaussianDensity :
    mu = volume.withDensity (fun x => ENNReal.ofReal
      (normalizingConstant * data.gaussianWeight x))

namespace GaussianPriorCompatibility

variable {d m : ℕ} {ι : Type*} [Countable ι]
  {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}

theorem density_nonneg (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) :
    0 ≤ prior.normalizingConstant * data.gaussianWeight x := by
  exact mul_nonneg prior.normalizingConstant_pos.le (Real.exp_nonneg _)

theorem density_measurable (prior : GaussianPriorCompatibility data mu) :
    Measurable (fun x => ENNReal.ofReal
      (prior.normalizingConstant * data.gaussianWeight x)) := by
  exact ((measurable_const.mul
    (measurable_gaussianWeight data)).ennreal_ofReal)

/-- The real density representing a compatible Gaussian prior is continuous.
This is the fixed-cell regularity input used before an area/Fubini argument;
it is distinct from the global probability normalisation, which a bare
compatibility witness deliberately does not assume. -/
theorem continuous_gaussianDensity (prior : GaussianPriorCompatibility data mu) :
    Continuous (fun x => prior.normalizingConstant * data.gaussianWeight x) := by
  exact continuous_const.mul (continuous_gaussianWeight data)

/-- On a compact physical cell, the genuine Gaussian-weighted residual
integrand is integrable with respect to ambient volume.  This establishes
finite fixed-cell evidence before any rescaled normal-tail argument; it does
not assert the one global `G_q` envelope required for the countable limit. -/
theorem integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
    (prior : GaussianPriorCompatibility data mu)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (epsilon : ℝ) (C : Set (NSRSAmbient d)) (hC : IsCompact C) :
    IntegrableOn (fun x =>
      (prior.normalizingConstant * data.gaussianWeight x) *
        residualGaussianLikelihood data epsilon x) C volume := by
  exact ((continuous_gaussianDensity prior).mul
    (continuous_residualGaussianLikelihood data hclean epsilon)).continuousOn.integrableOn_compact hC

/-- Exact finite-noise likelihood conversion for a literal measurable region.
This is the missing prior bridge: it puts the same Gaussian weight which
appears in `G_q` into the *actual* set integral.  It does not claim any local
coarea bound; N1 must still supply that bound from the nonlinear chart. -/
theorem setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
  (prior : GaussianPriorCompatibility data mu)
    (region : Set (NSRSAmbient d)) (hregion : MeasurableSet region)
    (epsilon : ℝ) :
    (∫ x in region, residualGaussianLikelihood data epsilon x ∂mu) =
      ∫ x in region,
        (prior.normalizingConstant * data.gaussianWeight x) *
          residualGaussianLikelihood data epsilon x ∂volume := by
  rcases prior with ⟨normalizingConstant, hconstant, hprior⟩
  subst mu
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (GaussianPriorCompatibility.density_measurable ⟨normalizingConstant, hconstant, rfl⟩)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
    (residualGaussianLikelihood data epsilon) hregion]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal
    (GaussianPriorCompatibility.density_nonneg ⟨normalizingConstant, hconstant, rfl⟩ x)]
  simp only [smul_eq_mul]

/-- The same bridge holds for a bounded observable numerator.  Keeping the
observable in the identity is what forces later evidence and
bounded-Lipschitz estimates to use one allocation and one `G_q` budget. -/
theorem setIntegral_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
    (prior : GaussianPriorCompatibility data mu)
    (region : Set (NSRSAmbient d)) (hregion : MeasurableSet region)
    (test : NSRSAmbient d → ℝ) (epsilon : ℝ) :
    (∫ x in region, test x * residualGaussianLikelihood data epsilon x ∂mu) =
      ∫ x in region,
        (prior.normalizingConstant * data.gaussianWeight x) *
          (test x * residualGaussianLikelihood data epsilon x) ∂volume := by
  rcases prior with ⟨normalizingConstant, hconstant, hprior⟩
  subst mu
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (GaussianPriorCompatibility.density_measurable ⟨normalizingConstant, hconstant, rfl⟩)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
    (fun x => test x * residualGaussianLikelihood data epsilon x) hregion]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal
    (GaussianPriorCompatibility.density_nonneg ⟨normalizingConstant, hconstant, rfl⟩ x)]
  simp only [smul_eq_mul]

/-- At every strictly positive noise level, the genuine full residual evidence
is strictly positive under any probability prior.  This is independent of the
Gaussian-compatibility hypothesis: the likelihood itself is a positive
exponential and a probability prior is nonzero.  It is the finite-noise
positivity input needed before the N3 limiting evidence order is available. -/
theorem residualEvidence_pos
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < VPSP.P1EnergyGapPosteriorTail.energyGapEvidence mu (residualEnergy data) epsilon := by
  letI : NeZero mu := ⟨by
    intro hzero
    have huniv : mu Set.univ = 1 := measure_univ
    rw [hzero] at huniv
    norm_num at huniv⟩
  have hintegrable : Integrable
      (VPSP.P1EnergyGapComplement.energyGapLikelihood (residualEnergy data) epsilon) mu :=
    VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  change Integrable (fun x : NSRSAmbient d =>
    Real.exp (-(residualEnergy data x) / (2 * epsilon ^ 2))) mu at hintegrable
  have hpositive := integral_exp_pos
    (μ := mu) (f := fun x : NSRSAmbient d =>
      -(residualEnergy data x) / (2 * epsilon ^ 2)) hintegrable
  simpa [VPSP.P1EnergyGapPosteriorTail.energyGapEvidence,
    VPSP.P1EnergyGapComplement.energyGapLikelihood] using hpositive

/-- The actual normalized finite-noise residual weight. It is defined from
the full ambient evidence, never from a selected cell. -/
def residualPosteriorWeight
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d))
    (epsilon : ℝ) (x : NSRSAmbient d) : ℝ :=
  residualGaussianLikelihood data epsilon x /
    VPSP.P1EnergyGapPosteriorTail.energyGapEvidence mu (residualEnergy data) epsilon

theorem residualPosteriorWeight_nonneg
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (x : NSRSAmbient d) :
    0 ≤ residualPosteriorWeight data mu epsilon x := by
  unfold residualPosteriorWeight
  exact div_nonneg (Real.exp_nonneg _)
    (residualEvidence_pos data hclean mu hepsilon).le

theorem measurable_residualPosteriorWeight
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (epsilon : ℝ) :
    Measurable (residualPosteriorWeight data mu epsilon) := by
  unfold residualPosteriorWeight
  rw [residualGaussianLikelihood_eq_energyGapLikelihood]
  exact (VPSP.P1EnergyGapPosteriorTail.measurable_energyGapLikelihood
    (measurable_residualEnergy data hclean) epsilon).div_const _

theorem integrable_residualPosteriorWeight
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (residualPosteriorWeight data mu epsilon) mu := by
  unfold residualPosteriorWeight
  have hintegrable : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  exact hintegrable.div_const _

theorem integral_residualPosteriorWeight_eq_one
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x, residualPosteriorWeight data mu epsilon x ∂mu) = 1 := by
  unfold residualPosteriorWeight
  rw [MeasureTheory.integral_div]
  unfold VPSP.P1EnergyGapPosteriorTail.energyGapEvidence
  rw [← residualGaussianLikelihood_eq_energyGapLikelihood]
  exact div_self (residualEvidence_pos data hclean mu hepsilon).ne'

/-- The true finite-noise NSR-S posterior law. It is a normalized
withDensity measure over the actual prior; it does not assume a limiting law
or a selected-core proxy. -/
def residualPosteriorMeasure
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d))
    (epsilon : ℝ) : Measure (NSRSAmbient d) :=
  mu.withDensity (fun x => ENNReal.ofReal (residualPosteriorWeight data mu epsilon x))

theorem residualPosteriorMeasure_univ
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    residualPosteriorMeasure data mu epsilon Set.univ = 1 := by
  unfold residualPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_residualPosteriorWeight data hclean mu hepsilon)
      (Filter.Eventually.of_forall
        (residualPosteriorWeight_nonneg data hclean mu hepsilon)),
    integral_residualPosteriorWeight_eq_one data hclean mu hepsilon]
  norm_num

theorem residualPosteriorMeasure_isProbability
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsProbabilityMeasure (residualPosteriorMeasure data mu epsilon) :=
  ⟨residualPosteriorMeasure_univ data hclean mu hepsilon⟩

/-- A total parameterisation used solely to meet the reusable posterior
assembly interface. On the research domain `epsilon > 0` it is definitionally
the genuine residual likelihood; the harmless constant branch is used only
outside that punctured neighbourhood. -/
def totalResidualLikelihood
    (data : NSRSFibreSkeleton d m ι) (epsilon : ℝ) (x : NSRSAmbient d) : ℝ :=
  if 0 < epsilon then residualGaussianLikelihood data epsilon x else 1

def totalResidualEvidence
    (data : NSRSFibreSkeleton d m ι) (mu : Measure (NSRSAmbient d))
    (epsilon : ℝ) : ℝ :=
  ∫ x, totalResidualLikelihood data epsilon x ∂mu

theorem totalResidualEvidence_pos
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (epsilon : ℝ) : 0 < totalResidualEvidence data mu epsilon := by
  by_cases hepsilon : 0 < epsilon
  · simp only [totalResidualEvidence, totalResidualLikelihood, if_pos hepsilon]
    simpa [VPSP.P1EnergyGapPosteriorTail.energyGapEvidence,
      residualGaussianLikelihood_eq_energyGapLikelihood] using
      residualEvidence_pos data hclean mu hepsilon
  · simp only [totalResidualEvidence, totalResidualLikelihood, if_neg hepsilon, integral_const]
    norm_num

def totalResidualPosteriorKernel
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu] :
    VPSP.P1StratifiedActualPosteriorLaw.NormalizedPosteriorKernel mu where
  density := totalResidualLikelihood data
  density_measurable := by
    intro epsilon
    by_cases hepsilon : 0 < epsilon
    · have heq : totalResidualLikelihood data epsilon =
          residualGaussianLikelihood data epsilon := by
        funext x
        simp [totalResidualLikelihood, hepsilon]
      rw [heq]
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact VPSP.P1EnergyGapPosteriorTail.measurable_energyGapLikelihood
        (measurable_residualEnergy data hclean) epsilon
    · have heq : totalResidualLikelihood data epsilon =
          fun _ : NSRSAmbient d => (1 : ℝ) := by
        funext x
        simp [totalResidualLikelihood, hepsilon]
      rw [heq]
      exact measurable_const
  density_nonneg := by
    intro epsilon x
    by_cases hepsilon : 0 < epsilon
    · rw [show totalResidualLikelihood data epsilon x =
          residualGaussianLikelihood data epsilon x by
          simp [totalResidualLikelihood, hepsilon]]
      exact Real.exp_nonneg _
    · rw [show totalResidualLikelihood data epsilon x = (1 : ℝ) by
          simp [totalResidualLikelihood, hepsilon]]
      norm_num
  density_integrable := by
    intro epsilon
    by_cases hepsilon : 0 < epsilon
    · have heq : totalResidualLikelihood data epsilon =
          residualGaussianLikelihood data epsilon := by
        funext x
        simp [totalResidualLikelihood, hepsilon]
      rw [heq]
      rw [residualGaussianLikelihood_eq_energyGapLikelihood]
      exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
        (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
    · have heq : totalResidualLikelihood data epsilon =
          fun _ : NSRSAmbient d => (1 : ℝ) := by
        funext x
        simp [totalResidualLikelihood, hepsilon]
      rw [heq]
      exact integrable_const _
  evidence := totalResidualEvidence data mu
  evidence_eq_integral := by intro epsilon; rfl
  evidence_pos := totalResidualEvidence_pos data hclean mu

theorem totalResidualPosteriorKernel_agrees_positive
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (totalResidualPosteriorKernel data hclean mu).posteriorMeasure epsilon =
      residualPosteriorMeasure data mu epsilon := by
  unfold VPSP.P1StratifiedActualPosteriorLaw.NormalizedPosteriorKernel.posteriorMeasure
    totalResidualPosteriorKernel totalResidualEvidence totalResidualLikelihood
    residualPosteriorMeasure residualPosteriorWeight
  simp only [if_pos hepsilon]
  congr 2

/-- A measurable observable of the finite-noise posterior is exactly its true
ambient likelihood numerator divided by full evidence. This is derived from
the concrete withDensity posterior measure, not supplied as a posterior-law
premise to the later BL assembly. -/
theorem integral_test_residualPosteriorMeasure_eq_normalized_numerator
    (data : NSRSFibreSkeleton d m ι)
    (hclean : VPSP.P2NSRSCleanStratumCompatibility.HasCleanStratumCompatibility data)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (test : NSRSAmbient d → ℝ) :
    (∫ z, test z ∂residualPosteriorMeasure data mu epsilon) =
      (∫ x, test x * residualGaussianLikelihood data epsilon x ∂mu) /
        VPSP.P1EnergyGapPosteriorTail.energyGapEvidence mu (residualEnergy data) epsilon := by
  have hweight_meas : Measurable (fun x =>
      ENNReal.ofReal (residualPosteriorWeight data mu epsilon x)) :=
    (measurable_residualPosteriorWeight data hclean mu epsilon).ennreal_ofReal
  have hweight_finite : ∀ᵐ x : NSRSAmbient d ∂mu,
      ENNReal.ofReal (residualPosteriorWeight data mu epsilon x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold residualPosteriorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hweight_meas hweight_finite]
  have htoReal : ∀ x : NSRSAmbient d,
      (ENNReal.ofReal (residualPosteriorWeight data mu epsilon x)).toReal =
        residualPosteriorWeight data mu epsilon x := fun x =>
    ENNReal.toReal_ofReal (residualPosteriorWeight_nonneg data hclean mu hepsilon x)
  simp_rw [htoReal, smul_eq_mul]
  unfold residualPosteriorWeight
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  field_simp [ne_of_gt (residualEvidence_pos data hclean mu hepsilon)]

end GaussianPriorCompatibility

end

end VPSP.P2NSRSGaussianPriorCompatibility

#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume
#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.continuous_gaussianDensity
#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.setIntegral_test_mul_residualGaussianLikelihood_eq_gaussianWeighted_volume
#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.residualEvidence_pos
#print axioms VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility.residualPosteriorMeasure_isProbability
