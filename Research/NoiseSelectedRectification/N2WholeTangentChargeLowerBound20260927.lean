import Research.NoiseSelectedRectification.N2SelectedCellSublevelFromGaussianEnvelope20260926
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The whole-tangent Gaussian envelope has a positive per-cell overhead.
If the product-coordinate Haar factors stay uniformly positive, its
explicit coefficients cannot be summable over all selected indices. -/

namespace VPSP.N2WholeTangentChargeLowerBound20260927

open MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2LinearProductRescaling
open VPSP.N2SelectedCellInverseJacobianLocalBound20260926
open VPSP.N2SelectedCellSublevelFromGaussianEnvelope20260926

noncomputable section

/-- A full-space Gaussian integral is at least one whenever its quadratic
rate is at most one; the dimension may be zero. -/
theorem one_le_integral_exp_neg_rate_norm_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (1 : ℝ) ≤ (∫ v : V, Real.exp (-b * ‖v‖ ^ 2)) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hbase : (1 : ℝ) ≤ Real.pi / b := by
    apply (le_div_iff₀ hb).2
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hexp : 0 ≤ (Module.finrank ℝ V : ℝ) / 2 := by positivity
  simpa using (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hexp)

theorem selectedCellDeterminantFloor_inv_ge_one
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ) :
    (1 : ℝ) ≤ (selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ := by
  unfold selectedCellDeterminantFloor
  simp only [one_div, inv_inv]
  have h : 0 ≤ (reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n) : ℝ) := by
    positivity
  linarith

/-- With a lower bound on the actual selected product Haar factor, every
whole-space coefficient is bounded away from zero independently of the
selected cell's physical size. -/
theorem selectedCellExplicitSublevelCharge_ge_Haar_baseline
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (n : ℕ)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
    Real.exp (1 / 2) * (linearProductHaarFactor L : ℝ) * prior.normalizingConstant ≤
      selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior := by
  dsimp only
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
  have hdet := selectedCellDeterminantFloor_inv_ge_one
    data hclean howner hnonescape hne n
  have hbase : (1 : ℝ) ≤ Real.exp (‖x‖ ^ 2 / 2) := by
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hnormal : (1 : ℝ) ≤
      (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
        Real.exp (-‖a‖ ^ 2 / 2)) := by
    convert one_le_integral_exp_neg_rate_norm_sq
      (V := (fderiv ℝ data.forward x).toLinearMap.range)
      (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    congr 1
    funext a
    congr 1
    ring
  have htangent : (1 : ℝ) ≤
      (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
        Real.exp (-‖u‖ ^ 2 / 4)) := by
    convert one_le_integral_exp_neg_rate_norm_sq
      (V := (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
      (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num) using 1
    congr 1
    funext u
    congr 1
    ring
  have hH : 0 ≤ (linearProductHaarFactor L : ℝ) :=
    (linearProductHaarFactor_pos L).le
  have hp : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  change Real.exp (1 / 2) * (linearProductHaarFactor L : ℝ) * prior.normalizingConstant ≤
    Real.exp (1 / 2) * (linearProductHaarFactor L : ℝ) *
      ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
      (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
        Real.exp (-‖a‖ ^ 2 / 2)) *
      (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
        Real.exp (-‖u‖ ^ 2 / 4))
  have hrest : prior.normalizingConstant ≤
      ((selectedCellDeterminantFloor data hclean howner hnonescape hne n)⁻¹ *
        prior.normalizingConstant * Real.exp (‖x‖ ^ 2 / 2)) *
      (∫ a : (fderiv ℝ data.forward x).toLinearMap.range,
        Real.exp (-‖a‖ ^ 2 / 2)) *
      (∫ u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
        Real.exp (-‖u‖ ^ 2 / 4)) := by
    calc
      prior.normalizingConstant =
          ((1 : ℝ) * prior.normalizingConstant * 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hrest hH) (Real.exp_nonneg (1 / 2))
  simpa only [mul_assoc] using hmul

/-- A uniform positive lower bound on the actual product-coordinate Haar
factors makes the whole-tangent explicit coefficients non-summable. This is
a conditional obstruction; the affine instance of that Haar bound is a
separate geometric claim. -/
theorem explicitSublevelCharges_tsum_eq_top_of_uniform_Haar_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    {h : ℝ} (hh : 0 < h)
    (hHlower : ∀ n,
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
      h ≤ (linearProductHaarFactor L : ℝ)) :
    (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) = ∞ := by
  let c : ℝ := Real.exp (1 / 2) * h * prior.normalizingConstant
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos (Real.exp_pos _) hh) prior.normalizingConstant_pos
  have hterm : ∀ n, ENNReal.ofReal c ≤ ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior) := by
    intro n
    have hbase := selectedCellExplicitSublevelCharge_ge_Haar_baseline
      data hclean howner hnonescape hne n prior
    have hfactor : c ≤
        Real.exp (1 / 2) *
          (linearProductHaarFactor
            ((euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num))
              (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n)).trans
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
          prior.normalizingConstant := by
      dsimp [c]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hHlower n) (Real.exp_nonneg _))
        prior.normalizingConstant_pos.le
    exact ENNReal.ofReal_mono (hfactor.trans hbase)
  have hsum := ENNReal.tsum_le_tsum hterm
  have hconst : (∑' n : ℕ, ENNReal.ofReal c) = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
  rw [hconst] at hsum
  exact top_unique hsum

/-- Conversely, summability of these exact whole-tangent coefficients forces
the selected Haar factors to have no positive uniform floor. This identifies
the geometric degeneracy that any proposed summability proof must explain. -/
theorem no_uniform_Haar_floor_of_explicitSublevelCharges_summable
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (hfinite : (∑' n, ENNReal.ofReal
      (selectedCellExplicitSublevelCharge data hclean howner hnonescape hne n prior)) ≠ ∞) :
    ¬ ∃ h : ℝ, 0 < h ∧ ∀ n,
      let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      let L := e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)
      h ≤ (linearProductHaarFactor L : ℝ) := by
  rintro ⟨h, hh, hH⟩
  exact hfinite (explicitSublevelCharges_tsum_eq_top_of_uniform_Haar_floor
    data hclean howner hnonescape hne prior hh hH)

end
end VPSP.N2WholeTangentChargeLowerBound20260927

#print axioms VPSP.N2WholeTangentChargeLowerBound20260927.one_le_integral_exp_neg_rate_norm_sq
#print axioms VPSP.N2WholeTangentChargeLowerBound20260927.selectedCellDeterminantFloor_inv_ge_one
#print axioms VPSP.N2WholeTangentChargeLowerBound20260927.selectedCellExplicitSublevelCharge_ge_Haar_baseline
#print axioms VPSP.N2WholeTangentChargeLowerBound20260927.explicitSublevelCharges_tsum_eq_top_of_uniform_Haar_floor
#print axioms VPSP.N2WholeTangentChargeLowerBound20260927.no_uniform_Haar_floor_of_explicitSublevelCharges_summable
