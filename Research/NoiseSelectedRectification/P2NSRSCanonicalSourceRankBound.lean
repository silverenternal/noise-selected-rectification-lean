import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

namespace VPSP.P2NSRSCanonicalSourceRankBound

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2CompactCellGaussianScaling

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  {data : NSRSFibreSkeleton d m ι} {μ : Measure (NSRSAmbient d)}

/-- The entire actual reciprocal-grid source, not a smaller replacement cell,
has a Gaussian-prior likelihood bound with its frozen derivative rank. -/
theorem exists_canonicalSource_mass_le_noise_pow_rank
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data μ)
    (alpha : ι) (x : data.stratum alpha) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      (∫ z in reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x,
        residualGaussianLikelihood data ε z ∂μ) ≤
          K * ε ^ Module.finrank ℝ (fderiv ℝ data.forward (x : NSRSAmbient d)).toLinearMap.range := by
  let r : ℝ := 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1)
  let e := canonicalTargetToAmbient data hclean (x : NSRSAmbient d)
  let φ := localCOVCellChart data hclean (x : NSRSAmbient d) e
  let S := localCOVCellSource (x : NSRSAmbient d) r
  let B := Metric.closedBall (x : NSRSAmbient d) r
  let C := φ '' B
  have hcert := reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner alpha x
  have hr : 0 < r := hcert.1
  have hsource := hcert.2.2.1
  have hdet : ∀ z ∈ S, r ≤ |(fderiv ℝ φ z).det| := hcert.2.2.2.2.2.2.2.1
  have hφ : ContDiff ℝ 1 φ :=
    contDiff_ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) e
  have hB : IsCompact B := isCompact_closedBall _ _
  have hC : IsCompact C := hB.image hφ.continuous
  have hSB : S ⊆ B := Metric.ball_subset_closedBall
  have hS : MeasurableSet S := localCOVCellSource_measurable _ _
  have hφS : φ '' S ⊆ C := image_mono hSB
  obtain ⟨K, hK, hGaussian⟩ := exists_compactCell_projectedGaussian_bound
    e.symm C hC (derivativeRangeProjection
      (fderiv ℝ data.forward (x : NSRSAmbient d)) data.target)
  let A := prior.normalizingConstant / r
  have hA : 0 ≤ A := (div_pos prior.normalizingConstant_pos hr).le
  refine ⟨A * K, mul_nonneg hA hK, ?_⟩
  intro ε hε
  let G : NSRSAmbient d → ℝ := fun w => Real.exp
    (-‖(e.symm w).fst - derivativeRangeProjection
      (fderiv ℝ data.forward (x : NSRSAmbient d)) data.target‖ ^ 2 / (2 * ε ^ 2))
  let D : NSRSAmbient d → ℝ := fun z => |(fderiv ℝ φ z).det|
  let W : NSRSAmbient d → ℝ := fun z =>
    (prior.normalizingConstant * data.gaussianWeight z) * residualGaussianLikelihood data ε z
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hD : Continuous D :=
    (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv one_ne_zero)).abs
  have hWint : IntegrableOn W S volume :=
    (prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
      hclean ε B hB).mono_set hSB
  have hDGint : IntegrableOn (fun z => A * (D z * G (φ z))) S volume :=
    ((continuous_const.mul (hD.mul (hG.comp hφ.continuous))).continuousOn.integrableOn_compact hB).mono_set hSB
  have hpoint (z : NSRSAmbient d) (hz : z ∈ S) : W z ≤ A * (D z * G (φ z)) := by
    have hw : data.gaussianWeight z ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hL : residualGaussianLikelihood data ε z ≤ G (φ z) := by
      have hp : (e.symm (φ z)).fst = derivativeRangeProjection
          (fderiv ℝ data.forward (x : NSRSAmbient d)) (data.forward z) :=
        ambientizedRankSelectedProductChart_fst data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z e
      have hn := (fderiv ℝ data.forward (x : NSRSAmbient d)).toLinearMap.range.norm_orthogonalProjectionOnto_apply_le
        (data.forward z - data.target)
      have hn' : ‖(e.symm (φ z)).fst - derivativeRangeProjection
          (fderiv ℝ data.forward (x : NSRSAmbient d)) data.target‖ ≤
          ‖data.residual z‖ := by
        rw [hp, ← map_sub]
        exact hn
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact neg_le_neg ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn')
    have hg : 0 ≤ G (φ z) := Real.exp_nonneg _
    have hratio : 1 ≤ D z / r := (one_le_div hr).mpr (hdet z hz)
    calc
      W z ≤ prior.normalizingConstant * residualGaussianLikelihood data ε z := by
        dsimp [W]
        exact mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left hw prior.normalizingConstant_pos.le)
          (Real.exp_nonneg _)
      _ ≤ prior.normalizingConstant * G (φ z) :=
        mul_le_mul_of_nonneg_left hL prior.normalizingConstant_pos.le
      _ ≤ (prior.normalizingConstant * G (φ z)) * (D z / r) := by
        simpa using mul_le_mul_of_nonneg_left hratio
          (mul_nonneg prior.normalizingConstant_pos.le hg)
      _ = A * (D z * G (φ z)) := by dsimp [A]; ring
  have hfirst : (∫ z in S, W z) ≤ A * ∫ w in φ '' S, G w := by
    have hm := integral_mono_ae hWint hDGint
      ((ae_restrict_mem hS).mono (fun z hz => hpoint z hz))
    rw [integral_const_mul] at hm
    have hcov := integralOn_localCOVCellImage_eq_integralOn_actualDerivative
      data hclean (x : NSRSAmbient d) e r hsource G
    change (∫ w in φ '' S, G w) = ∫ z in S, D z * G (φ z) at hcov
    rwa [← hcov] at hm
  have hsecond : (∫ w in φ '' S, G w) ≤ ∫ w in C, G w :=
    setIntegral_mono_set (hG.continuousOn.integrableOn_compact hC)
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
      (Filter.Eventually.of_forall hφS)
  change (∫ z in S, residualGaussianLikelihood data ε z ∂μ) ≤ _
  rw [prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume _ hS]
  exact (hfirst.trans (mul_le_mul_of_nonneg_left hsecond hA)).trans
    ((mul_le_mul_of_nonneg_left (hGaussian ε hε) hA).trans_eq (mul_assoc _ _ _).symm)

open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface

/-- The unchanged canonical allocated cell inherits its source's rank-power
bound. The derived constant may depend on the allocation index. -/
theorem exists_canonicalAllocatedCell_mass_le_noise_pow_rank
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (prior : GaussianPriorCompatibility data μ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data ε z ∂μ) ≤
          K * ε ^ Module.finrank ℝ
            (fderiv ℝ data.forward
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n :
                NSRSAmbient d)).toLinearMap.range := by
  let alpha := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n
  let x := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let S := reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x
  have hS : MeasurableSet S :=
    (reciprocalGridCanonicalOwnedCOVCellSource_isOpen data hclean howner alpha x).measurableSet
  have hcell := measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n
  have hsubset : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆ S :=
    nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n
  obtain ⟨K, hK, hbound⟩ := exists_canonicalSource_mass_le_noise_pow_rank
    hclean howner prior alpha x
  refine ⟨K, hK, ?_⟩
  intro ε hε
  refine le_trans ?_ (hbound ε hε)
  change (∫ z in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
    residualGaussianLikelihood data ε z ∂μ) ≤ ∫ z in S, residualGaussianLikelihood data ε z ∂μ
  rw [prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume _ hcell,
    prior.setIntegral_residualGaussianLikelihood_eq_gaussianWeighted_volume _ hS]
  have hint : IntegrableOn (fun z =>
      (prior.normalizingConstant * data.gaussianWeight z) * residualGaussianLikelihood data ε z)
      S volume :=
    (prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
      hclean ε _ (isCompact_closedBall (x : NSRSAmbient d) _)).mono_set
      Metric.ball_subset_closedBall
  exact setIntegral_mono_set hint
    (Filter.Eventually.of_forall (fun z => mul_nonneg (prior.density_nonneg z) (Real.exp_nonneg _)))
    (Filter.Eventually.of_forall hsubset)

end
end VPSP.P2NSRSCanonicalSourceRankBound

#print axioms VPSP.P2NSRSCanonicalSourceRankBound.exists_canonicalSource_mass_le_noise_pow_rank
#print axioms VPSP.P2NSRSCanonicalSourceRankBound.exists_canonicalAllocatedCell_mass_le_noise_pow_rank
