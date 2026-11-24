import Research.NoiseSelectedRectification.P2NSRSInverseCellProjectedGaussian
import Research.NoiseSelectedRectification.P2NSRSNormalGaussianIntegrability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace VPSP.P2CompactCellGaussianScaling

open MeasureTheory Set
open VPSP.P2NSRSNormalGaussianIntegrability

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

theorem integral_shiftedGaussian_eq_noise_pow
    (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ a : A, Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))) =
      epsilon ^ Module.finrank ℝ A * ∫ a : A, Real.exp (-‖a‖ ^ 2 / 2) := by
  rw [integral_sub_right_eq_self (fun a : A =>
    Real.exp (-‖a‖ ^ 2 / (2 * epsilon ^ 2))) a0]
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun a : A => Real.exp (-‖a‖ ^ 2 / 2)) hepsilon.le
  convert hscale using 1
  · congr 1
    funext a
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hepsilon)]
    field_simp
  · rfl

theorem integrable_shiftedGaussian
    (a0 : A) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (fun a : A => Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))) volume := by
  have h := (integrable_realGaussian_norm (V := A)
    (show 0 < 1 / (2 * epsilon ^ 2) by positivity)).comp_sub_right a0
  convert h using 1
  funext a
  congr 1
  ring

/-- Gaussian integration on a compact cell after a fixed product linear
coordinate change has the precise normal-rank noise power. -/
theorem exists_compactCell_projectedGaussian_bound
    (e : E ≃L[ℝ] A × T) (S : Set E) (hS : IsCompact S) (a0 : A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ epsilon : ℝ, 0 < epsilon →
      (∫ w in S, Real.exp (-‖(e w).fst - a0‖ ^ 2 / (2 * epsilon ^ 2))) ≤
        K * epsilon ^ Module.finrank ℝ A := by
  let C := e '' S
  let TC := Prod.snd '' C
  have hC : IsCompact C := hS.image e.continuous
  have hTC : IsCompact TC := hC.image continuous_snd
  letI : (volume : Measure (A × T)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let h : NNReal := ((volume : Measure E).map e).addHaarScalarFactor
    (volume : Measure (A × T))
  have hmap : (volume : Measure E).map e = h • (volume : Measure (A × T)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let G0 := ∫ a : A, Real.exp (-‖a‖ ^ 2 / 2)
  let K : ℝ := (h : ℝ) * volume.real TC * G0
  have hG0 : 0 ≤ G0 := integral_nonneg (fun _ => Real.exp_nonneg _)
  refine ⟨K, mul_nonneg (mul_nonneg h.coe_nonneg ENNReal.toReal_nonneg) hG0, ?_⟩
  intro epsilon hepsilon
  let g : A → ℝ := fun a => Real.exp (-‖a - a0‖ ^ 2 / (2 * epsilon ^ 2))
  have hg : Integrable g volume := integrable_shiftedGaussian a0 hepsilon
  have hprod : IntegrableOn (fun p : A × T => g p.fst)
      (univ ×ˢ TC) volume := by
    have hconst : IntegrableOn (fun _ : T => (1 : ℝ)) TC volume :=
      (continuous_const : Continuous (fun _ : T => (1 : ℝ))).continuousOn.integrableOn_compact hTC
    have hh := (hg.integrableOn (s := univ)).mul_prod hconst
    simpa only [IntegrableOn, mul_one, Measure.prod_restrict, Measure.volume_eq_prod] using hh
  have hsubset : C ⊆ univ ×ˢ TC := by
    intro p hp
    exact ⟨mem_univ _, mem_image_of_mem Prod.snd hp⟩
  have hmono : (∫ p in C, g p.fst) ≤ ∫ p in univ ×ˢ TC, g p.fst :=
    setIntegral_mono_set hprod (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
      (Filter.Eventually.of_forall hsubset)
  have htransport : (∫ w in S, g (e w).fst) = (h : ℝ) * ∫ p in C, g p.fst := by
    have hm := e.toHomeomorph.measurableEmbedding.setIntegral_map
      (μ := (volume : Measure E)) (fun p => g p.fst) C
    change (∫ p in C, g p.fst ∂Measure.map e volume) =
      ∫ w in e ⁻¹' C, g (e w).fst at hm
    have hpre : e ⁻¹' C = S := e.injective.preimage_image S
    rw [hpre, hmap, Measure.restrict_smul, integral_smul_nnreal_measure] at hm
    exact hm.symm
  rw [htransport]
  calc
    (h : ℝ) * (∫ p in C, g p.fst) ≤
        (h : ℝ) * ∫ p in univ ×ˢ TC, g p.fst :=
      mul_le_mul_of_nonneg_left hmono h.coe_nonneg
    _ = (h : ℝ) * ((∫ a : A, g a) * volume.real TC) := by
      congr 1
      simpa only [mul_one, setIntegral_univ, integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply_univ, Measure.volume_eq_prod] using
        (setIntegral_prod_mul g (fun _ : T => (1 : ℝ)) univ TC
          (μ := (volume : Measure A)) (ν := (volume : Measure T)))
    _ = K * epsilon ^ Module.finrank ℝ A := by
      rw [show (∫ a : A, g a) = epsilon ^ Module.finrank ℝ A * G0 from
        integral_shiftedGaussian_eq_noise_pow a0 hepsilon]
      dsimp [K]
      ring

open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSInverseCellProjectedGaussian

/-- Actual Gaussian-prior physical mass on a compact C1 inverse chart cell
has the local rank power bound. The constant is derived from the actual
Jacobian, fixed linear coordinate transport and finite tangent volume. -/
theorem exists_actualPhysicalCellMass_le_noise_pow_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu) (x : NSRSAmbient d)
    (C : Set (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : IsCompact C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ epsilon : ℝ, 0 < epsilon →
      (∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) '' C,
          residualGaussianLikelihood data epsilon z ∂mu) ≤
        K * epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range := by
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  have hS : IsCompact (e ⁻¹' C) := e.toHomeomorph.isCompact_preimage.mpr hC
  obtain ⟨M, hM, hmass⟩ := exists_uniform_physicalCellMass_le_projectedGaussianIntegral
    hclean prior x C hC htarget hagree hc1
  obtain ⟨K, hK, hgaussian⟩ := exists_compactCell_projectedGaussian_bound
    eRaw (e ⁻¹' C) hS (derivativeRangeProjection (fderiv ℝ data.forward x) data.target)
  refine ⟨M * K, mul_nonneg hM hK, ?_⟩
  intro epsilon hepsilon
  have hcoord : (∫ w in e ⁻¹' C,
      Real.exp (-‖(e w).fst - derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))) ≤
      K * epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range :=
    hgaussian epsilon hepsilon
  exact (hmass epsilon hepsilon).trans
    ((mul_le_mul_of_nonneg_left hcoord hM).trans_eq (mul_assoc _ _ _).symm)

/-- At an actual owned stratum point, derive the positive-radius compact
cell and its noise-independent rank-power mass constant from the F-side
regularity and ownership certificates. No chart or budget is supplied. -/
theorem exists_positiveRadius_actualCellMass_le_noise_pow_rank
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        (∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) ''
            Metric.closedBall (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x) r,
            residualGaussianLikelihood data epsilon z ∂mu) ≤
          K * epsilon ^ Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range := by
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let eRaw := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
    (fderiv ℝ data.forward x).toLinearMap.range
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
  obtain ⟨L, r, hr, hcompact, _hmeas, _hlip, htarget, hcell, _hcov⟩ :=
    VPSP.P2NSRSEuclideanInverseCOV.exists_compact_owned_euclideanLocalInverseCOVCell
      data hclean howner alpha hx eRaw.symm
  refine ⟨r, hr, ?_⟩
  exact exists_actualPhysicalCellMass_le_noise_pow_rank hclean prior x _
    hcompact htarget (fun q hq => (hcell q hq).1) (fun q hq => (hcell q hq).2.1)

end
end VPSP.P2CompactCellGaussianScaling

#print axioms VPSP.P2CompactCellGaussianScaling.integral_shiftedGaussian_eq_noise_pow
#print axioms VPSP.P2CompactCellGaussianScaling.integrable_shiftedGaussian
#print axioms VPSP.P2CompactCellGaussianScaling.exists_compactCell_projectedGaussian_bound
#print axioms VPSP.P2CompactCellGaussianScaling.exists_actualPhysicalCellMass_le_noise_pow_rank
#print axioms VPSP.P2CompactCellGaussianScaling.exists_positiveRadius_actualCellMass_le_noise_pow_rank
