import Research.NoiseSelectedRectification.N2AffineCertifiedBallProvenanceConstructor20260927
import Research.NoiseSelectedRectification.P2NSRSFiniteHeadPosteriorSuppression
import Research.NoiseSelectedRectification.P2BoundedLipschitzWeakTopology

/-! Uniform unit-BL finite-head control for one actually constructed affine
certified allocation. Every head and complement below uses that same `A`. -/

namespace VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSFiniteHeadPosteriorSuppression
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N2AffineCertifiedBallProvenanceConstructor20260927
open VPSP.N3AffineActualFullEvidenceLimit20260926

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The finite head is formed from the *same certified ambient cells* whose
actual likelihood limits were proved in the affine ball construction. -/
def certifiedHeadRegion
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (N : ℕ) : Set Plane :=
  ⋃ i ∈ Finset.range N, A.anchored.ambientCell i

theorem measurableSet_certifiedHeadRegion
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (N : ℕ) :
    MeasurableSet (certifiedHeadRegion A N) :=
  (Finset.range N).measurableSet_biUnion
    (fun i _ => A.anchored.ambient_measurable i)

/-- Exact scalar full-minus-head identity for the actual certified cells;
the omitted quantity is the likelihood integral of their literal physical
complement. -/
theorem fullEvidence_sub_certifiedHead_eq_complement
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (N : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z : Plane, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) -
      ∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior =
      ∫ z in (certifiedHeadRegion A N)ᶜ,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let f := residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
  let H := certifiedHeadRegion A N
  have hf : Integrable f affineSheetStandardGaussianPrior := by
    change Integrable (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) _
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood _
      (measurable_residualEnergy affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg affineSheetNSRSSkeleton) hepsilon
  have hH : MeasurableSet H := measurableSet_certifiedHeadRegion A N
  have hhead : (∫ z in H, f z ∂affineSheetStandardGaussianPrior) =
      ∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i, f z ∂affineSheetStandardGaussianPrior := by
    change (∫ z in ⋃ i ∈ Finset.range N, A.anchored.ambientCell i,
      f z ∂affineSheetStandardGaussianPrior) = _
    exact integral_biUnion_finset (Finset.range N)
      (fun i _ => A.anchored.ambient_measurable i)
      (fun i _ j _ hij => A.anchored.ambient_pairwise_disjoint hij)
      (fun i _ => hf.integrableOn)
  have hsplit := (integral_add_compl hH hf).symm
  change (∫ z : Plane, f z ∂affineSheetStandardGaussianPrior) =
    (∫ z in H, f z ∂affineSheetStandardGaussianPrior) +
      ∫ z in Hᶜ, f z ∂affineSheetStandardGaussianPrior at hsplit
  change (∫ z : Plane, f z ∂affineSheetStandardGaussianPrior) -
      (∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i, f z ∂affineSheetStandardGaussianPrior) =
      ∫ z in Hᶜ, f z ∂affineSheetStandardGaussianPrior
  rw [← hhead]
  linarith

/-- The observable finite-head identity uses exactly the ambient cells of `A`. -/
theorem integral_certifiedPosterior_eq_head_add_complement
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (N : ℕ) (test : Plane → ℝ) (htest : IsUnitBoundedLipschitz test)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) =
      (∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i,
          test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon) +
      ∫ z in (certifiedHeadRegion A N)ᶜ,
        test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  letI : IsProbabilityMeasure (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have ht : Integrable test (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) :=
    Integrable.of_bound htest.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => htest.1 z)
  have hh := measurableSet_certifiedHeadRegion A N
  rw [(integral_add_compl hh ht).symm]
  congr 1
  change (∫ z in ⋃ i ∈ Finset.range N, A.anchored.ambientCell i,
    test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) = _
  exact integral_biUnion_finset (Finset.range N)
    (fun i _ => A.anchored.ambient_measurable i)
    (fun i _ j _ hij => A.anchored.ambient_pairwise_disjoint hij)
    (fun i _ => ht.integrableOn)

/-- Uniform unit-BL error is bounded by the actual posterior complement mass. -/
theorem dist_certifiedPosterior_head_le_complement_mass
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (N : ℕ) (test : Plane → ℝ) (htest : IsUnitBoundedLipschitz test)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    dist (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon)
      (∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i,
          test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon) ≤
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (certifiedHeadRegion A N)ᶜ).toReal := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  letI : IsProbabilityMeasure (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon) :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  rw [integral_certifiedPosterior_eq_head_add_complement A N test htest hepsilon,
    dist_eq_norm]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon)
    (s := (certifiedHeadRegion A N)ᶜ)
    (f := test) (C := 1) (measure_lt_top _ _)
    (fun z _ => htest.1 z)
  simpa only [add_sub_cancel_left, one_mul, Measure.real_def] using h

/-- The same bound expressed through literal likelihood on the certified
complement and the actual full evidence. -/
theorem dist_certifiedPosterior_head_le_normalized_complement
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (N : ℕ) (test : Plane → ℝ) (htest : IsUnitBoundedLipschitz test)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    dist (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon)
      (∑ i ∈ Finset.range N,
        ∫ z in A.anchored.ambientCell i,
          test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon) ≤
      (∫ z in (certifiedHeadRegion A N)ᶜ,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) /
      (∫ z, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  rw [← residualPosteriorMeasure_toReal_apply affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetStandardGaussianPrior _
    (measurableSet_certifiedHeadRegion A N).compl hepsilon]
  exact dist_certifiedPosterior_head_le_complement_mass A N test htest hepsilon

/-- One actually constructed certified allocation has a finite ambient-cell
head approximating its actual posterior uniformly over every unit-BL test. -/
theorem exists_affineCertifiedAllocation_eventual_uniformBL_head :
    ∃ A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∀ eta : ℝ, 0 < eta →
        ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
          ∀ test : Plane → ℝ, IsUnitBoundedLipschitz test →
            dist (∫ z, test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
              affineSheetStandardGaussianPrior epsilon)
              (∑ i ∈ Finset.range N,
                ∫ z in A.anchored.ambientCell i,
                  test z ∂residualPosteriorMeasure affineSheetNSRSSkeleton
                    affineSheetStandardGaussianPrior epsilon) < eta := by
  obtain ⟨A, hA⟩ := exists_affineCertifiedAllocation_actualFiniteHead
  refine ⟨A, ?_⟩
  intro eta heta
  let full : ℝ → ℝ := fun epsilon =>
    (∫ z : Plane, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) / epsilon
  let cell : ℕ → ℝ → ℝ := fun i epsilon =>
    (∫ z in A.anchored.ambientCell i,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) / epsilon
  have hdelta : 0 < eta / 4 := by positivity
  obtain ⟨N, hhead⟩ := hA (eta / 4) hdelta
  have hfloor : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (1 : ℝ) / 2 < full epsilon := by
    have hclose := (Metric.tendsto_nhds.mp
      tendsto_affine_actualFullEvidence_div_epsilon_eq_one) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [hclose] with epsilon heps
    rw [Real.dist_eq] at heps
    dsimp only [full]
    linarith [(abs_lt.mp heps).1]
  refine ⟨N, ?_⟩
  filter_upwards [hhead, hfloor, self_mem_nhdsWithin] with
    epsilon herror hfloorε hepsilon
  let rawFull := ∫ z : Plane,
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior
  let rawComp := ∫ z in (certifiedHeadRegion A N)ᶜ,
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior
  have hsplit := fullEvidence_sub_certifiedHead_eq_complement A N hepsilon
  have hcompnorm : full epsilon - ∑ i ∈ Finset.range N, cell i epsilon =
      rawComp / epsilon := by
    dsimp only [full, cell]
    rw [← Finset.sum_div, ← sub_div]
    exact congrArg (fun t : ℝ => t / epsilon) hsplit
  have hcompSmall : rawComp / epsilon < eta / 4 := by
    change dist (full epsilon) (∑ i ∈ Finset.range N, cell i epsilon) < eta / 4
      at herror
    rw [Real.dist_eq] at herror
    rw [← hcompnorm]
    exact (abs_lt.mp herror).2
  have hfloorPos : 0 < full epsilon := by linarith
  have hratio : rawComp / rawFull < eta := by
    have hmul : eta * ((1 : ℝ) / 2) < eta * full epsilon :=
      mul_lt_mul_of_pos_left hfloorε heta
    have hnorm : (rawComp / epsilon) / full epsilon < eta := by
      apply (div_lt_iff₀ hfloorPos).2
      linarith
    calc
      rawComp / rawFull = (rawComp / epsilon) / full epsilon := by
        dsimp only [full]
        exact (div_div_div_cancel_right₀ hepsilon.ne' _ _).symm
      _ < eta := hnorm
  intro test htest
  have hdist := dist_certifiedPosterior_head_le_normalized_complement
    A N test htest hepsilon
  change dist _ _ ≤ rawComp / rawFull at hdist
  exact hdist.trans_lt hratio

end
end VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927

#print axioms VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927.fullEvidence_sub_certifiedHead_eq_complement
#print axioms VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927.integral_certifiedPosterior_eq_head_add_complement
#print axioms VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927.dist_certifiedPosterior_head_le_normalized_complement
#print axioms VPSP.N3AffineCertifiedPosteriorFiniteHeadBL20260927.exists_affineCertifiedAllocation_eventual_uniformBL_head
