import Research.NoiseSelectedRectification.N3AffineActualPosteriorPhysicalLaw20260926
import Research.NoiseSelectedRectification.N3AffineActualComplementLimit20260926

/-! The genuine posterior restricted to the same promoted affine physical
region has the full posterior's physical bounded-Lipschitz limit. -/

namespace VPSP.N3AffineActualPromotedRegionBL20260926

open Set Filter Topology MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.N3AffineActualPosteriorPhysicalLaw20260926
open VPSP.N3AffineActualComplementLimit20260926
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

/-- Unit bounded tests have an omitted-region integral bounded by its actual
posterior mass. -/
theorem norm_setIntegral_unit_test_le_mass
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X)
    (test : X → ℝ) (htest : IsUnitBoundedLipschitz test) :
    ‖∫ x in S, test x ∂μ‖ ≤ (μ S).toReal := by
  have hbound := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (f := test) (s := S) (by exact measure_lt_top _ _)
    (fun x _ => htest.1 x)
  simpa only [one_mul, Measure.real] using hbound

/-- The project's algebraic normalization of a restriction has the exact
conditional expectation integral, with no positivity silently assumed. -/
theorem integral_affineNormalize_restrict
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (test : X → ℝ) :
    (∫ x, test x ∂affineNormalizeMeasure (μ.restrict A)) =
      (μ A).toReal⁻¹ * ∫ x in A, test x ∂μ := by
  unfold affineNormalizeMeasure
  rw [integral_smul_measure, Measure.restrict_apply_univ]
  simp only [ENNReal.toReal_inv, smul_eq_mul]

/-- With the literal canonical promoted region, the *unnormalized
restriction of the full posterior* has the same physical BL limit as the
complete law. The theorem retains the exact `hnonescape` needed to name and
control that selected allocation. -/
theorem tendsto_affineActualPosterior_promotedRegion_BL_integral
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (test : NSRSAmbient 2 → ℝ) (htest : IsUnitBoundedLipschitz test) :
    Tendsto (fun epsilon : ℝ =>
      ∫ z in nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne,
        test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, test z ∂affineActualZeroFibreGaussianLaw)) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let A := nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hA : MeasurableSet A :=
    measurableSet_nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hcomp : Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon Aᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    VPSP.P2NSRSDerivedPosteriorComplement.tendsto_residualPosteriorMeasure_complement_toReal_zero
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hne
      affineSheetStandardGaussianPrior
      affineSheet_standardGaussianPriorCompatibility hnonescape
  have hcompInt : Tendsto (fun epsilon : ℝ =>
      ∫ z in Aᶜ, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hcomp
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    letI : IsProbabilityMeasure
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon) :=
      residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetStandardGaussianPrior hepsilon
    exact norm_setIntegral_unit_test_le_mass _ Aᶜ test htest
  have hfull :=
    affineActualPosterior_boundedLipschitzConverges_zeroFibreGaussian test htest
  have hsub : Tendsto (fun epsilon : ℝ =>
      (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) -
      ∫ z in Aᶜ, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, test z ∂affineActualZeroFibreGaussianLaw)) := by
    simpa only [sub_zero] using hfull.sub hcompInt
  apply hsub.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hint : Integrable test
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) := by
    apply Integrable.of_bound (C := 1)
    · exact htest.measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall htest.1
  have hsplit := integral_add_compl hA hint
  simp only [A] at *
  linarith

/-- The actual posterior conditioned on the original canonical promoted
physical region. At noises where that region has zero mass the algebraic
normalization is zero; the theorem below proves positive mass eventually. -/
def affineActualPromotedConditionalPosterior
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (epsilon : ℝ) : Measure (NSRSAmbient 2) :=
  affineNormalizeMeasure
    ((residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon).restrict
      (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne))

/-- The canonical promoted region has posterior probability tending to one,
so its normalized restriction is a true probability law at all sufficiently
small positive noises. -/
theorem tendsto_affineActualPromotedRegionPosteriorMass_one
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let A := nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hA : MeasurableSet A :=
    measurableSet_nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hcomp :=
    VPSP.P2NSRSDerivedPosteriorComplement.tendsto_residualPosteriorMeasure_complement_toReal_zero
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hne
      affineSheetStandardGaussianPrior
      affineSheet_standardGaussianPriorCompatibility hnonescape
  have hsub : Tendsto (fun epsilon : ℝ =>
      1 - (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon Aᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hcomp)
  apply hsub.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hsum := probReal_add_probReal_compl
    (μ := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) hA
  simp only [A, Measure.real] at *
  linarith

theorem eventually_affineActualPromotedConditionalPosterior_isProbability
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      IsProbabilityMeasure
        (affineActualPromotedConditionalPosterior hnonescape hne epsilon) := by
  have hmass := tendsto_affineActualPromotedRegionPosteriorMass_one hnonescape hne
  filter_upwards [hmass.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with epsilon hpos hepsilon
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  letI : IsProbabilityMeasure
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  unfold affineActualPromotedConditionalPosterior
  apply VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924.affineNormalizeMeasure_isProbability
  · simpa only [Measure.restrict_apply_univ] using
      (ENNReal.toReal_pos_iff.mp hpos).1
  · exact measure_ne_top _ _

/-- The genuinely conditioned canonical promoted-region posterior has the
same named physical zero-fibre Gaussian BL limit. The region and its
nonescape witness are exactly those used in the selected-cell partition. -/
theorem affineActualPromotedConditionalPosterior_boundedLipschitzConverges
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    BoundedLipschitzConverges
      (affineActualPromotedConditionalPosterior hnonescape hne)
      affineActualZeroFibreGaussianLaw := by
  intro test htest
  let A := nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  have hmass := tendsto_affineActualPromotedRegionPosteriorMass_one hnonescape hne
  have hinv : Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon A).toReal⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [inv_one, A] using hmass.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hnum := tendsto_affineActualPosterior_promotedRegion_BL_integral
    hnonescape hne test htest
  have hmul : Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon A).toReal⁻¹ *
      ∫ z in A, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, test z ∂affineActualZeroFibreGaussianLaw)) := by
    simpa only [one_mul, A] using hinv.mul hnum
  apply hmul.congr'
  filter_upwards with epsilon
  exact (integral_affineNormalize_restrict
    (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) A test).symm

end
end VPSP.N3AffineActualPromotedRegionBL20260926

#print axioms VPSP.N3AffineActualPromotedRegionBL20260926.tendsto_affineActualPosterior_promotedRegion_BL_integral
#print axioms VPSP.N3AffineActualPromotedRegionBL20260926.affineActualPromotedConditionalPosterior_boundedLipschitzConverges
