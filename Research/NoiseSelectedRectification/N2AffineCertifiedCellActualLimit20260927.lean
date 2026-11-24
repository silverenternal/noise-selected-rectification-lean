import Research.NoiseSelectedRectification.N2AffineCertifiedCellTraceDCT20260927
import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926
import Research.NoiseSelectedRectification.N2MassConservationFiniteHeadTail20260927

/-! Actual likelihood limits for affine certified cells under an explicit
a.e. normal-ray indicator trace condition on the *same* ambient cell. -/

namespace VPSP.N2AffineCertifiedCellActualLimit20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N2AffineGlobalPhysicalProductDensity20260926
open VPSP.N2AffineCertifiedPhysicalCoefficient20260927
open VPSP.N2AffineCertifiedCellTraceDCT20260927
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.P2NormalOnlyAffineRescaling
open VPSP.N2MassConservationFiniteHeadTail20260927
open VPSP.N3AffineActualFullEvidenceLimit20260926

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Plane := NSRSAmbient 2

def certifiedGlobalCell
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ) :
    Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹' A.anchored.ambientCell i

theorem measurableSet_certifiedGlobalCell
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ) :
    MeasurableSet (certifiedGlobalCell A i) :=
  (A.anchored.ambient_measurable i).preimage
    continuous_affineSheetGlobalProductCoordinateInv.measurable

theorem affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam (t : ℝ) :
    affineSheetGlobalProductCoordinateInv (0, t) = affineSheetHorizontalParam t := by
  rw [affineSheetHorizontalParam_eq_pairToPlane]
  rfl

/-- Actual real likelihood on a measurable ambient cell equals the common
physical normal×tangent density integral on its exact global-coordinate
preimage. -/
theorem affine_actualCell_eq_commonLebesgueProduct
    (S : Set Plane) (hS : MeasurableSet S)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in S, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) =
      ∫ p in affineSheetGlobalProductCoordinateInv ⁻¹' S,
        affineCommonRealDensity epsilon p ∂((volume : Measure ℝ).prod volume) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let C := affineSheetGlobalProductCoordinateInv ⁻¹' S
  have hC : MeasurableSet C := hS.preimage
    continuous_affineSheetGlobalProductCoordinateInv.measurable
  have hleft : IntegrableOn
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) S
      affineSheetStandardGaussianPrior := by
    have h := VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood
      affineSheetStandardGaussianPrior
      (VPSP.P2NSRSPromotedComplementTail.measurable_residualEnergy
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (VPSP.P2NSRSPromotedComplementTail.residualEnergy_nonneg
        affineSheetNSRSSkeleton) hepsilon
    rw [← VPSP.P2NSRSPromotedComplementTail.residualGaussianLikelihood_eq_energyGapLikelihood]
      at h
    exact h.integrableOn
  have hright : IntegrableOn (affineCommonRealDensity epsilon) C
      ((volume : Measure ℝ).prod volume) :=
    (integrable_affineCommonRealDensity epsilon).integrableOn
  have hleft0 : 0 ≤ᵐ[affineSheetStandardGaussianPrior.restrict S]
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon :=
    Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hright0 : 0 ≤ᵐ[((volume : Measure ℝ).prod volume).restrict C]
      affineCommonRealDensity epsilon :=
    Filter.Eventually.of_forall (affineCommonRealDensity_nonneg epsilon)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hleft0) (integral_nonneg_of_ae hright0)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hleft hleft0,
    ofReal_integral_eq_lintegral_ofReal hright hright0]
  have hpre : affineSheetGlobalProductCoordinate ⁻¹' C = S := by
    ext z
    simp only [C, Set.mem_preimage]
    rw [affineSheetGlobalProductCoordinate_left_inv]
  have hm := map_affine_fullLikelihood_eq_commonLebesgueDensity epsilon
  have happ := congrArg (fun μ : Measure (ℝ × ℝ) => μ C) hm
  rw [Measure.map_apply continuous_affineSheetGlobalProductCoordinate.measurable hC,
    hpre, withDensity_apply _ hS, withDensity_apply _ hC] at happ
  simpa only [ofReal_affineCommonRealDensity] using happ

private theorem affineCommonRealDensity_rescaled_eq
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : ℝ × ℝ) :
    affineCommonRealDensity epsilon (normalAffine 0 epsilon p) =
      (gaussianPDFReal 0 1 (epsilon * p.1) * Real.exp (-(p.1 ^ 2) / 2)) *
        gaussianPDFReal 0 1 p.2 := by
  have hcancel : (epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) = p.1 ^ 2 / 2 := by
    field_simp [hepsilon.ne']
  have hneg : -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) =
      -(p.1 ^ 2) / 2 := by
    calc
      -(epsilon * p.1) ^ 2 / (2 * epsilon ^ 2) =
          -((epsilon * p.1) ^ 2 / (2 * epsilon ^ 2)) := by ring
      _ = -(p.1 ^ 2 / 2) := by rw [hcancel]
      _ = -(p.1 ^ 2) / 2 := by ring
  simp only [affineCommonRealDensity, normalAffine, zero_add, smul_eq_mul]
  rw [hneg]

/-- Exact rescaling of the real likelihood integral on any measurable affine
ambient cell, expressed with its literal global-coordinate preimage. -/
theorem affine_actualCell_div_epsilon_eq_movingIntegral
    (S : Set Plane) (hS : MeasurableSet S)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in S, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
      ∂affineSheetStandardGaussianPrior) / epsilon =
      ∫ p : ℝ × ℝ,
        (if normalAffine 0 epsilon p ∈ affineSheetGlobalProductCoordinateInv ⁻¹' S
          then (1 : ℝ) else 0) *
          ((gaussianPDFReal 0 1 (epsilon * p.1) *
            Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2)
        ∂((volume : Measure ℝ).prod volume) := by
  let C := affineSheetGlobalProductCoordinateInv ⁻¹' S
  have hC : MeasurableSet C := hS.preimage
    continuous_affineSheetGlobalProductCoordinateInv.measurable
  rw [affine_actualCell_eq_commonLebesgueProduct S hS hepsilon]
  have hscale := setIntegral_div_noise_pow_eq_indicator
    (volume : Measure ℝ) (0 : ℝ) hepsilon C hC
      (affineCommonRealDensity epsilon)
  simpa only [Module.finrank_self, pow_one, C, Set.indicator,
    affineCommonRealDensity_rescaled_eq hepsilon, ite_mul, one_mul, zero_mul,
    Set.mem_preimage] using hscale

/-- The zero-normal product limit has the correctly normalized tangent
Gaussian coefficient on the exact zero section of any measurable cell. -/
theorem affine_zeroTrace_integral_eq_gaussian_tangent_integral
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    (∫ p : ℝ × ℝ,
      (if (0, p.2) ∈ C then (1 : ℝ) else 0) *
        ((gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2)
      ∂((volume : Measure ℝ).prod volume)) =
      ∫ t in {t : ℝ | (0, t) ∈ C}, gaussianPDFReal 0 1 t := by
  let B : Set ℝ := {t | (0, t) ∈ C}
  have hB : MeasurableSet B := hC.preimage (by fun_prop :
    Measurable (fun t : ℝ => ((0 : ℝ), t)))
  have hfun : (fun p : ℝ × ℝ =>
      (if (0, p.2) ∈ C then (1 : ℝ) else 0) *
        ((gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2)) =
      (Set.univ ×ˢ B).indicator (fun p : ℝ × ℝ =>
        (gaussianPDFReal 0 1 0 * Real.exp (-(p.1 ^ 2) / 2)) *
          gaussianPDFReal 0 1 p.2) := by
    funext p
    by_cases hp : p.2 ∈ B
    · have hpc : (0, p.2) ∈ C := hp
      simp only [if_pos hpc, one_mul, indicator_of_mem
        (show p ∈ Set.univ ×ˢ B from ⟨mem_univ _, hp⟩)]
    · have hpc : (0, p.2) ∉ C := hp
      simp only [if_neg hpc, zero_mul, indicator_of_notMem
        (show p ∉ Set.univ ×ˢ B from fun h => hp h.2)]
  rw [hfun, integral_indicator (MeasurableSet.univ.prod hB)]
  have hprod := setIntegral_prod_mul
    (fun u : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(u ^ 2) / 2))
    (gaussianPDFReal 0 1) Set.univ B
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  rw [hprod]
  simp only [setIntegral_univ, integral_const_mul,
    affine_normalGaussian_coefficient_eq_one, one_mul]
  rfl

/-- Actual fixed-cell likelihood producer on the *same* certified ambient
cell, under the explicit a.e. normal-ray trace condition. -/
theorem tendsto_affine_certifiedCell_likelihood_div_epsilon
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ)
    (htrace : HasAENormalIndicatorTrace (certifiedGlobalCell A i)) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in A.anchored.ambientCell i,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (affineCertifiedPhysicalCoefficient A i).toReal) := by
  let S := A.anchored.ambientCell i
  let C := certifiedGlobalCell A i
  have hS : MeasurableSet S := A.anchored.ambient_measurable i
  have hC : MeasurableSet C := measurableSet_certifiedGlobalCell A i
  have hDCT := tendsto_affine_movingCell_integral_of_ae_trace C hC htrace
  have heq : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in S, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) / epsilon =
      ∫ p : ℝ × ℝ,
        (if normalAffine 0 epsilon p ∈ C then (1 : ℝ) else 0) *
          ((gaussianPDFReal 0 1 (epsilon * p.1) *
            Real.exp (-(p.1 ^ 2) / 2)) * gaussianPDFReal 0 1 p.2)
        ∂((volume : Measure ℝ).prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact affine_actualCell_div_epsilon_eq_movingIntegral S hS hepsilon
  have hB : {t : ℝ | (0, t) ∈ C} =
      affineSheetHorizontalParam ⁻¹' (S ∩ affineSheetNSRSSkeleton.zeroFibre) := by
    ext t
    have hz : affineSheetHorizontalParam t ∈ affineSheetNSRSSkeleton.zeroFibre := by
      rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
      exact Set.mem_range_self t
    simp only [C, certifiedGlobalCell, Set.mem_setOf_eq, Set.mem_preimage,
      affineSheetGlobalProductCoordinateInv_zero_eq_horizontalParam,
      Set.mem_inter_iff, hz, and_true]
    rfl
  have hnonneg : 0 ≤ ∫ t in {t : ℝ | (0, t) ∈ C},
      gaussianPDFReal 0 1 t :=
    integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t
  have hcharge : (∫ t in {t : ℝ | (0, t) ∈ C}, gaussianPDFReal 0 1 t) =
      (affineCertifiedPhysicalCoefficient A i).toReal := by
    rw [affineCertifiedPhysicalCoefficient_eq_gaussian_integral]
    rw [← hB]
    exact (ENNReal.toReal_ofReal hnonneg).symm
  rw [affine_zeroTrace_integral_eq_gaussian_tangent_integral C hC,
    hcharge] at hDCT
  exact hDCT.congr' (heq.mono fun epsilon h => h.symm)

/-- A directly verifiable subclass: in the literal global coordinate, the
certified ambient cell is a normal window containing zero times a tangent
set. Its tangent boundary need not be null. -/
theorem tendsto_affine_certifiedCell_likelihood_div_epsilon_of_normalWindow
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility) (i : ℕ)
    (a b : ℝ) (ha : a < 0) (hb : 0 < b) (T : Set ℝ)
    (hshape : certifiedGlobalCell A i = Set.Ioo a b ×ˢ T) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in A.anchored.ambientCell i,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (affineCertifiedPhysicalCoefficient A i).toReal) := by
  apply tendsto_affine_certifiedCell_likelihood_div_epsilon
  rw [hshape]
  exact hasAENormalIndicatorTrace_normalWindow_prod a b ha hb T

/-- The complete scoped mass-conservation route: if every cell of this exact
certified allocation has the a.e. normal trace, one finite head captures the
actual full affine evidence at rank-one scale. No `G_q` equality is used. -/
theorem exists_eventual_affine_certifiedHead_fullEvidence_dist_lt
    (A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (htrace : ∀ i, HasAENormalIndicatorTrace (certifiedGlobalCell A i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      dist
        ((∫ z : Plane,
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
            ∂affineSheetStandardGaussianPrior) / epsilon)
        (∑ i ∈ Finset.range N,
          (∫ z in A.anchored.ambientCell i,
            residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
              ∂affineSheetStandardGaussianPrior) / epsilon) < δ := by
  exact exists_eventual_finiteHead_dist_lt_of_mass_conservation
    (𝓝[>] (0 : ℝ))
    (fun i epsilon =>
      (∫ z in A.anchored.ambientCell i,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    (fun epsilon =>
      (∫ z : Plane,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
    (fun i => (affineCertifiedPhysicalCoefficient A i).toReal) 1
    tendsto_affine_actualFullEvidence_div_epsilon_eq_one
    (fun i => tendsto_affine_certifiedCell_likelihood_div_epsilon A i (htrace i))
    (hasSum_affineCertifiedPhysicalCoefficient_toReal_one A) hδ

end
end VPSP.N2AffineCertifiedCellActualLimit20260927

#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.affine_actualCell_eq_commonLebesgueProduct
#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.affine_actualCell_div_epsilon_eq_movingIntegral
#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.affine_zeroTrace_integral_eq_gaussian_tangent_integral
#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.tendsto_affine_certifiedCell_likelihood_div_epsilon
#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.tendsto_affine_certifiedCell_likelihood_div_epsilon_of_normalWindow
#print axioms VPSP.N2AffineCertifiedCellActualLimit20260927.exists_eventual_affine_certifiedHead_fullEvidence_dist_lt
