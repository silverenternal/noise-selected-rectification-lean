import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

namespace VPSP.P2NSRSInverseCellProjectedGaussian

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- Contractivity of the frozen range projection bounds the actual residual
through the exact inverse-chart coordinate, without a Taylor surrogate. -/
theorem norm_projectedCoordinate_le_residual
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (q : WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q) :
    ‖q.fst - derivativeRangeProjection (fderiv ℝ data.forward x) data.target‖ ≤
      ‖data.residual (euclideanRankSelectedProductCoordinateLocalInverse
        data.forward (hclean.1.of_le (by norm_num)) x q)‖ := by
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  have hfst := congrArg (fun p => p.fst) (chart.right_inv hq)
  change derivativeRangeProjection (fderiv ℝ data.forward x)
    (data.forward (chart.symm q)) = q.fst at hfst
  rw [hagree, ← hfst, ← map_sub]
  exact (fderiv ℝ data.forward x).toLinearMap.range.norm_orthogonalProjectionOnto_apply_le
    (data.forward (chart.symm q) - data.target)

/-- The literal local inverse likelihood has an exact projected Gaussian
upper bound at every positive noise level. -/
theorem residualGaussianLikelihood_le_projectedGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (q : WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x q =
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    residualGaussianLikelihood data epsilon
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q) ≤
      Real.exp (-‖q.fst - derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) := by
  have hnorm := norm_projectedCoordinate_le_residual data hclean x q hq hagree
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact neg_le_neg ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm)

/-- On a compact actual inverse cell, the Jacobian/prior multiplier has a
noise-independent bound derived from C1 regularity. Thus true physical mass
is bounded by the projected Gaussian integral without assuming a cell budget. -/
theorem exists_uniform_physicalCellMass_le_projectedGaussianIntegral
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
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ∃ M : ℝ, 0 ≤ M ∧ ∀ epsilon : ℝ, 0 < epsilon →
      (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) ≤
        M * ∫ w in e ⁻¹' C, Real.exp
          (-‖(e w).fst - derivativeRangeProjection (fderiv ℝ data.forward x)
            data.target‖ ^ 2 / (2 * epsilon ^ 2)) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let S := e ⁻¹' C
  let A : NSRSAmbient d → ℝ := fun w => |(fderiv ℝ phi w).det| *
    (prior.normalizingConstant * data.gaussianWeight (phi w))
  have hS : IsCompact S := e.toHomeomorph.isCompact_preimage.mpr hC
  have hphi : ∀ w ∈ S, ContDiffAt ℝ 1 phi w := by
    intro w hw
    exact (hc1 (e w) hw).comp w e.contDiff.contDiffAt
  have hdet : ContinuousOn (fun w => |(fderiv ℝ phi w).det|) S := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      ((hphi w hw).continuousAt_fderiv (by norm_num)).continuousWithinAt).abs
  have hdensity : ContinuousOn
      (fun w => prior.normalizingConstant * data.gaussianWeight (phi w)) S := by
    intro w hw
    exact prior.continuous_gaussianDensity.continuousAt.comp_continuousWithinAt
      (hphi w hw).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hdet.mul hdensity)
  let M := max B 0
  refine ⟨M, le_max_right _ _, ?_⟩
  intro epsilon hepsilon
  let G : NSRSAmbient d → ℝ := fun w => Real.exp
    (-‖(e w).fst - derivativeRangeProjection (fderiv ℝ data.forward x)
      data.target‖ ^ 2 / (2 * epsilon ^ 2))
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  have hGint : IntegrableOn (fun w => M * G w) S volume :=
    (continuous_const.mul hG).continuousOn.integrableOn_compact hS
  have hLInt := integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    hclean prior x C hC hc1 epsilon
  rw [integralOn_euclideanLocalInverse_image_residualGaussianLikelihood_eq_gaussianCOV
    hclean prior x C hC.measurableSet htarget hagree hc1 epsilon]
  suffices h : (∫ w in S, A w * residualGaussianLikelihood data epsilon (phi w)) ≤
      M * ∫ w in S, G w by
    simpa only [A, phi, S, G, Xi, e, mul_assoc] using h
  rw [← integral_const_mul]
  apply integral_mono_ae
    (show IntegrableOn (fun w => A w * residualGaussianLikelihood data epsilon (phi w)) S volume by
      simpa [A, phi, S, Xi, e, mul_assoc] using hLInt) hGint
  filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
  have hAnonneg : 0 ≤ A w :=
    mul_nonneg (abs_nonneg _) (prior.density_nonneg _)
  have hAbound : A w ≤ M := by
    exact (le_abs_self _).trans ((hB w hw).trans (le_max_left _ _))
  calc
    A w * residualGaussianLikelihood data epsilon (phi w) ≤ A w * G w := by
      apply mul_le_mul_of_nonneg_left _ hAnonneg
      exact residualGaussianLikelihood_le_projectedGaussian data hclean x (e w)
        (htarget hw) (hagree (e w) hw) hepsilon
    _ ≤ M * G w := mul_le_mul_of_nonneg_right hAbound (Real.exp_nonneg _)

end
end VPSP.P2NSRSInverseCellProjectedGaussian

#print axioms VPSP.P2NSRSInverseCellProjectedGaussian.norm_projectedCoordinate_le_residual
#print axioms VPSP.P2NSRSInverseCellProjectedGaussian.residualGaussianLikelihood_le_projectedGaussian
#print axioms VPSP.P2NSRSInverseCellProjectedGaussian.exists_uniform_physicalCellMass_le_projectedGaussianIntegral
