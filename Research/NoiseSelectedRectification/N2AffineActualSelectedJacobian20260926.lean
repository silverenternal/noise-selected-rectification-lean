import Research.NoiseSelectedRectification.N2SelectedCellOffFibreWeightedMajorant20260926
import Research.NoiseSelectedRectification.N2WithinCellAffineGap20260926

/-!
For the literal affine-sheet witness the *actual* canonical square chart is
translation.  Hence its finite-noise Jacobian is exactly one on every
selected cell; the reciprocal-grid determinant floor is unnecessary here.
This is a local geometric atom and does not assert a global tangent budget.
-/

namespace VPSP.N2AffineActualSelectedJacobian20260926

open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSLocalCOVCell
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N2WithinCellAffineGap20260926
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.N2SelectedCellProjectedGaussian20260926
open VPSP.N2SelectedCellIntegratedGaussian20260926
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open MeasureTheory

noncomputable section

theorem affine_selected_chart_fderiv_eq_id
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (z : NSRSAmbient 2) :
    fderiv ℝ (localCOVCellChart affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : NSRSAmbient 2)
      (nearLevelCanonicalAllocationTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)) z =
      ContinuousLinearMap.id ℝ (NSRSAmbient 2) := by
  have hfun : localCOVCellChart affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : NSRSAmbient 2)
      (nearLevelCanonicalAllocationTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) =
      fun z => z - (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : NSRSAmbient 2) := by
    funext z
    exact affine_selected_chart_eq_sub hnonescape hne n z
  rw [hfun, fderiv_sub_const]
  exact fderiv_id

theorem affine_selectedCellInverseJacobian_eq_one
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (w : NSRSAmbient 2) :
    selectedCellInverseJacobian affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n w = 1 := by
  unfold selectedCellInverseJacobian localCOVCellDerivative
  rw [affine_selected_chart_fderiv_eq_id hnonescape hne n]
  change |LinearMap.det (LinearMap.id : NSRSAmbient 2 →ₗ[ℝ] NSRSAmbient 2)|⁻¹ = 1
  simp

/-- The affine actual inverse-COV density has a uniform normal envelope.
The coefficient is the Gaussian-prior normalizer, independent of both the
selected index and noise scale. Tangent decay is a separate estimate. -/
theorem affine_selectedCOVDensity_le_uniform_projectedGaussian
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient 2)}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton mu)
    (w : NSRSAmbient 2)
    (hw : w ∈ selectedCellChartImage affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    selectedCellCOVDensity affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
      prior epsilon w ≤
    prior.normalizingConstant *
      selectedCellProjectedGaussian affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n epsilon w := by
  let ψ := selectedCellPhysicalInverse affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let W := affineSheetNSRSSkeleton.gaussianWeight (ψ w)
  let L := residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (ψ w)
  let H := selectedCellProjectedGaussian affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n epsilon w
  have hW : W ≤ 1 := by
    dsimp [W, NSRSFibreSkeleton.gaussianWeight]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hL : L ≤ H :=
    selectedCell_residualGaussianLikelihood_le_projectedGaussian
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n w hw hepsilon
  have hL0 : 0 ≤ L := Real.exp_nonneg _
  have hH0 : 0 ≤ H := Real.exp_nonneg _
  unfold selectedCellCOVDensity
  rw [affine_selectedCellInverseJacobian_eq_one hnonescape hne n, one_mul]
  change (prior.normalizingConstant * W) * L ≤ prior.normalizingConstant * H
  calc
    (prior.normalizingConstant * W) * L ≤ prior.normalizingConstant * L := by
      apply mul_le_mul_of_nonneg_right _ hL0
      simpa using mul_le_mul_of_nonneg_left hW prior.normalizingConstant_pos.le
    _ ≤ prior.normalizingConstant * H :=
      mul_le_mul_of_nonneg_left hL prior.normalizingConstant_pos.le

end
end VPSP.N2AffineActualSelectedJacobian20260926

#print axioms VPSP.N2AffineActualSelectedJacobian20260926.affine_selected_chart_fderiv_eq_id
#print axioms VPSP.N2AffineActualSelectedJacobian20260926.affine_selectedCellInverseJacobian_eq_one
#print axioms VPSP.N2AffineActualSelectedJacobian20260926.affine_selectedCOVDensity_le_uniform_projectedGaussian
