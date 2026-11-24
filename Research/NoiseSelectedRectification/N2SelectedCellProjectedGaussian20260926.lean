import Research.NoiseSelectedRectification.N2SelectedCellIntrinsicInverseGram20260926
import Research.NoiseSelectedRectification.N2SelectedCellInverseJacobianLocalBound20260926
import Research.NoiseSelectedRectification.P2NSRSInverseCellProjectedGaussian

/-! The true selected physical inverse inherits the frozen projected Gaussian
bound on its entire selected coordinate image, without strict-Xi agreement. -/

namespace VPSP.N2SelectedCellProjectedGaussian20260926

open Set MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

theorem selectedCell_euclideanCoordinate_mem_chart_target
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    e w ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let ambient := nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n
  obtain ⟨z, hz, hwz⟩ := hw
  have hsource : z ∈ chart.source := by
    have hsub := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
      data hclean howner hnonescape hne n hz
    have hcert := (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).2.2.1
    exact hcert (by simpa only [x, chart, canonicalSourceOfIndex,
      reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource,
      nearLevelCanonicalAllocationIndex, nearLevelCanonicalAllocationLabel,
      nearLevelCanonicalAllocationBase] using hsub)
  have htarget : ambient.symm w ∈ chart.target := by
    rw [← hwz]
    change ambient.symm (ambient (chart z)) ∈ chart.target
    simpa using chart.map_source hsource
  change WithLp.toLp 2 (ambient.symm w) ∈
    (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target
  exact (mem_euclideanRankSelectedProductChart_target_iff
    data.forward (hclean.1.of_le (by norm_num)) x _).2 htarget

/-- The frozen range projection of the true residual is exactly the first
selected normal coordinate. The residual norm therefore dominates its
normal-coordinate displacement from the target. -/
theorem selectedCell_normal_displacement_le_residual
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    ‖(e w).fst - derivativeRangeProjection (fderiv ℝ data.forward x) data.target‖ ≤
      ‖data.residual (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)‖ := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  have htarget : e w ∈ chart.target :=
    selectedCell_euclideanCoordinate_mem_chart_target data hclean howner hnonescape hne n w hw
  have hfst := congrArg (fun p => p.fst) (chart.right_inv htarget)
  have hψ : ψ w = chart.symm (e w) := by
    have he : e w = WithLp.toLp 2
        ((nearLevelCanonicalAllocationTargetToAmbient data hclean howner hnonescape hne n).symm w) := rfl
    rw [he]
    exact selectedCellPhysicalInverse_eq_euclideanChart_symm
      data hclean howner hnonescape hne n w
  change ‖(e w).fst - derivativeRangeProjection (fderiv ℝ data.forward x) data.target‖ ≤
    ‖data.residual (ψ w)‖
  change derivativeRangeProjection (fderiv ℝ data.forward x)
    (data.forward (chart.symm (e w))) = (e w).fst at hfst
  rw [hψ, ← hfst, ← map_sub]
  exact (fderiv ℝ data.forward x).toLinearMap.range.norm_orthogonalProjectionOnto_apply_le
    (data.forward (chart.symm (e w)) - data.target)

theorem selectedCell_residualGaussianLikelihood_le_projectedGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    residualGaussianLikelihood data epsilon
      (selectedCellPhysicalInverse data hclean howner hnonescape hne n w) ≤
      Real.exp (-‖(e w).fst - derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2)) := by
  have hnorm := selectedCell_normal_displacement_le_residual
    data hclean howner hnonescape hne n w hw
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact neg_le_neg ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm)

/-- A pointwise bound for the *actual* whole-cell inverse-COV integrand, with
an explicit cell-dependent constant. The normal Gaussian is epsilon-uniform;
the countable sum of these constants remains a separate task. -/
theorem selectedCell_inverseCOV_integrand_le_projectedGaussian
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (w : NSRSAmbient d)
    (hw : w ∈ selectedCellChartImage data hclean howner hnonescape hne n)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    selectedCellInverseJacobian data hclean howner hnonescape hne n w *
      ((prior.normalizingConstant * data.gaussianWeight
        (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) *
        residualGaussianLikelihood data epsilon
          (selectedCellPhysicalInverse data hclean howner hnonescape hne n w)) ≤
      (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        (prior.normalizingConstant * Real.exp
          (-‖(e w).fst - derivativeRangeProjection
            (fderiv ℝ data.forward x) data.target‖ ^ 2 / (2 * epsilon ^ 2))) := by
  let ψ := selectedCellPhysicalInverse data hclean howner hnonescape hne n
  let J := selectedCellInverseJacobian data hclean howner hnonescape hne n w
  let G := Real.exp
    (-‖((euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)) w).fst -
      derivativeRangeProjection (fderiv ℝ data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        data.target‖ ^ 2 / (2 * epsilon ^ 2))
  have hJ : 0 ≤ J := by
    unfold J selectedCellInverseJacobian
    positivity
  have hJbound : J ≤
      (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ :=
    selectedCellInverseJacobian_le_floor_inv data hclean howner hnonescape hne n w hw
  have hweight : data.gaussianWeight (ψ w) ≤ 1 := by
    unfold NSRSFibreSkeleton.gaussianWeight
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hweight_nonneg : 0 ≤ data.gaussianWeight (ψ w) := Real.exp_nonneg _
  have hL : residualGaussianLikelihood data epsilon (ψ w) ≤ G :=
    selectedCell_residualGaussianLikelihood_le_projectedGaussian
      data hclean howner hnonescape hne n w hw hepsilon
  have hLnonneg : 0 ≤ residualGaussianLikelihood data epsilon (ψ w) := Real.exp_nonneg _
  have hGnonneg : 0 ≤ G := Real.exp_nonneg _
  have hC : prior.normalizingConstant * data.gaussianWeight (ψ w) ≤
      prior.normalizingConstant := by
    simpa using mul_le_mul_of_nonneg_left hweight prior.normalizingConstant_pos.le
  change J * ((prior.normalizingConstant * data.gaussianWeight (ψ w)) *
    residualGaussianLikelihood data epsilon (ψ w)) ≤
    (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
      (prior.normalizingConstant * G)
  calc
    J * ((prior.normalizingConstant * data.gaussianWeight (ψ w)) *
        residualGaussianLikelihood data epsilon (ψ w)) ≤
      J * (prior.normalizingConstant * residualGaussianLikelihood data epsilon (ψ w)) := by
        apply mul_le_mul_of_nonneg_left _ hJ
        exact mul_le_mul_of_nonneg_right hC hLnonneg
    _ ≤ J * (prior.normalizingConstant * G) := by
      apply mul_le_mul_of_nonneg_left _ hJ
      exact mul_le_mul_of_nonneg_left hL prior.normalizingConstant_pos.le
    _ ≤ (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        (prior.normalizingConstant * G) := by
      exact mul_le_mul_of_nonneg_right hJbound
        (mul_nonneg prior.normalizingConstant_pos.le hGnonneg)

end
end VPSP.N2SelectedCellProjectedGaussian20260926

#print axioms VPSP.N2SelectedCellProjectedGaussian20260926.selectedCell_residualGaussianLikelihood_le_projectedGaussian
#print axioms VPSP.N2SelectedCellProjectedGaussian20260926.selectedCell_inverseCOV_integrand_le_projectedGaussian
