import Research.NoiseSelectedRectification.N2WholeTangentChargeLowerBound20260927
import Research.NoiseSelectedRectification.P2LinearProductHaarNormDet
import Research.NoiseSelectedRectification.P2NSRSEuclideanNormalTangentAssembly
import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924
import Research.NoiseSelectedRectification.N2LiveNormalGramFsideBound20260926

/-! The full-tangent charge obstruction stated in geometric Gram coordinates. -/

namespace VPSP.N2WholeTangentGramObstruction20260927

open MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2LinearProductRescaling VPSP.P2LinearProductHaarNormDet
open VPSP.P2NSRSEuclideanNormalTangentAssembly
open VPSP.N1AffineCramerNormalGram20260924
open VPSP.N2LiveNormalGramFsideBound20260926
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926
open VPSP.N2WholeTangentChargeLowerBound20260927

noncomputable section

/-- A uniform upper bound on the complete rank-selected product derivative
Gram forces the explicit full-tangent charge to be nonsummable. -/
theorem explicitSublevelCharges_tsum_eq_top_of_uniform_productGram_ceiling
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    {M : ℝ} (hM : 0 < M)
    (hGram : ∀ n,
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      normalGramFactor e.toContinuousLinearMap ≤ M) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) = ∞ := by
  apply explicitSublevelCharges_tsum_eq_top_of_uniform_Haar_floor
    data hclean howner hnonescape hne prior (h := M⁻¹) (inv_pos.mpr hM)
  intro n
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  have hpositive : 0 < normalGramFactor e.toContinuousLinearMap :=
    normalGramFactor_pos_of_injective _ e.injective
  have hbound : normalGramFactor e.toContinuousLinearMap ≤ M := hGram n
  change M⁻¹ ≤ (linearProductHaarFactor
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ)
  rw [linearProductHaarFactor_eq_inv_normalGram]
  simpa only [one_div] using one_div_le_one_div_of_le hpositive hbound

/-- The complete product derivative Gram is exactly the intrinsic Gram
defined from F; this works at every point, with no affine premise. -/
theorem complete_productDerivative_normalGram_eq_intrinsic
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d) :
    normalGramFactor
      (euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).toContinuousLinearMap =
      data.normalGram x := by
  rw [normalGramFactor, coe_euclideanRankSelectedProductDerivativeEquiv]
  rw [normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor]
  exact (normalGramFactor_rankSelectedNormalRestriction_eq data.forward x).symm

/-- An upper bound on F's own intrinsic normal Gram along the actual selected
bases rules out summability of the crude whole-tangent coefficients. -/
theorem explicitSublevelCharges_tsum_eq_top_of_intrinsicGram_ceiling
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    {M : ℝ} (hM : 0 < M)
    (hGram : ∀ n, data.normalGram
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) ≤ M) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) = ∞ := by
  apply explicitSublevelCharges_tsum_eq_top_of_uniform_productGram_ceiling
    data hclean howner hnonescape hne prior hM
  intro n
  dsimp only
  rw [complete_productDerivative_normalGram_eq_intrinsic data hclean]
  exact hGram n

/-- A uniform operator bound on dF at the literal selected bases is enough
to rule out the whole-tangent coefficient sum. The estimate is about the
actual F derivative and carries no separate atlas coefficient. -/
theorem explicitSublevelCharges_tsum_eq_top_of_selectedBase_derivative_bound
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    {M : ℝ} (hM : 1 ≤ M)
    (hderiv : ∀ n v, ‖fderiv ℝ data.forward
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) v‖ ≤
      M * ‖v‖) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) = ∞ := by
  apply explicitSublevelCharges_tsum_eq_top_of_intrinsicGram_ceiling
    data hclean howner hnonescape hne prior
    (M := M ^ d) (pow_pos (lt_of_lt_of_le zero_lt_one hM) _)
  intro n
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase
    data hclean howner hnonescape hne n
  have hpoint := normalGram_le_derivative_bound_pow data x M
    (zero_le_one.trans hM) (hderiv n)
  have hdim : Module.finrank ℝ (submersionNormalSpace data.forward x) ≤ d := by
    simpa [NSRSAmbient] using (submersionNormalSpace data.forward x).finrank_le
  exact hpoint.trans (pow_le_pow_right₀ hM hdim)

/-- The complete affine rank-selected Euclidean product derivative, rather
than merely the local selected chart or tangent block, has unit Gram. -/
theorem affine_complete_productDerivative_normalGram_eq_one
    (x : NSRSAmbient 2) :
    normalGramFactor
      (euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x).toContinuousLinearMap = 1 := by
  rw [normalGramFactor]
  rw [coe_euclideanRankSelectedProductDerivativeEquiv]
  rw [normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor]
  exact affineSheet_submersionNormalGram_eq_one x

/-- Consequently the exact physical-to-raw-product Haar factor is one at
every affine base point. This factor belongs to the complete linear product
map, not to the selected local chart alone. -/
theorem affine_complete_productHaar_eq_one (x : NSRSAmbient 2) :
    (linearProductHaarFactor
      ((euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) = 1 := by
  rw [linearProductHaarFactor_eq_inv_normalGram,
    affine_complete_productDerivative_normalGram_eq_one]
  norm_num

/-- The literal affine selected family makes the crude whole-tangent
per-cell coefficient sum diverge. The selected family still requires its
explicit canonical nonescape premise. -/
theorem affine_explicitSublevelCharges_tsum_eq_top
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient 2)}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton mu) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership
        hnonescape hne n prior)) = ∞ := by
  apply explicitSublevelCharges_tsum_eq_top_of_uniform_productGram_ceiling
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne prior
    (M := 1) (by norm_num)
  intro n
  dsimp only
  change normalGramFactor
    (euclideanRankSelectedProductDerivativeEquiv affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).toContinuousLinearMap ≤ 1
  rw [affine_complete_productDerivative_normalGram_eq_one]

end
end VPSP.N2WholeTangentGramObstruction20260927

#print axioms VPSP.N2WholeTangentGramObstruction20260927.explicitSublevelCharges_tsum_eq_top_of_uniform_productGram_ceiling
#print axioms VPSP.N2WholeTangentGramObstruction20260927.complete_productDerivative_normalGram_eq_intrinsic
#print axioms VPSP.N2WholeTangentGramObstruction20260927.explicitSublevelCharges_tsum_eq_top_of_intrinsicGram_ceiling
#print axioms VPSP.N2WholeTangentGramObstruction20260927.explicitSublevelCharges_tsum_eq_top_of_selectedBase_derivative_bound
#print axioms VPSP.N2WholeTangentGramObstruction20260927.affine_complete_productDerivative_normalGram_eq_one
#print axioms VPSP.N2WholeTangentGramObstruction20260927.affine_complete_productHaar_eq_one
#print axioms VPSP.N2WholeTangentGramObstruction20260927.affine_explicitSublevelCharges_tsum_eq_top
