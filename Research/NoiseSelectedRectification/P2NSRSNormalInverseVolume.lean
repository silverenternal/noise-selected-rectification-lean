import Research.NoiseSelectedRectification.P2NSRSNormalGramBase

/-!
# Reciprocal volume of the actual NSR-S normal inverse

The NSR-S target density uses the reciprocal normal Gram factor.  This file
checks that orientation at the actual rank-selected normal linear equivalence:
the metric Jacobian of its inverse is exactly `normalGram⁻¹`.  It is a
base-point linear calibration for A4, not a nonlinear tube rescaling or a
posterior limit.
-/

namespace VPSP.P2NSRSNormalInverseVolume

open MeasureTheory
open Module
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNormalGramBase

noncomputable section

/-- At every literal stratum base, the inverse of the genuine rank-selected
normal derivative has rectangular metric Jacobian exactly equal to the
reciprocal F-side normal Gram.  The proof uses the determinant identity of a
linear equivalence and the already checked forward normal-volume calibration;
it does not introduce a chart determinant or an auxiliary normal frame. -/
theorem normDet_rankSelectedNormalRestrictionEquiv_symm_eq_reciprocal_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    (rankSelectedNormalRestrictionEquiv data.forward x).symm.toContinuousLinearMap.toLinearMap.normDet =
      (data.normalGram x)⁻¹ := by
  let e := rankSelectedNormalRestrictionEquiv data.forward x
  let a := e.toContinuousLinearMap.toLinearMap.normDet
  let b := e.symm.toContinuousLinearMap.toLinearMap.normDet
  have hdim : finrank ℝ ((fderiv ℝ data.forward x).toLinearMap.range) =
      finrank ℝ (submersionNormalSpace data.forward x) := by
    exact e.symm.toLinearEquiv.finrank_eq
  have hcomp : e.toContinuousLinearMap.toLinearMap ∘ₗ
      e.symm.toContinuousLinearMap.toLinearMap = LinearMap.id := by
    exact LinearMap.ext fun q => e.apply_symm_apply q
  have hprod : 1 = a * b := by
    rw [← LinearMap.normDet_id (𝕜 := ℝ)
      (U := (fderiv ℝ data.forward x).toLinearMap.range)]
    rw [← hcomp]
    exact LinearMap.normDet_comp_of_finrank_eq _ _ hdim
  have ha_eq : a = data.normalGram x := by
    rw [show a = normalGramFactor e.toContinuousLinearMap by rfl,
      normalGramFactor_rankSelectedNormalRestrictionEquiv_eq,
      normalGram_eq_trueNormalGram]
  have ha : a ≠ 0 := by
    rw [ha_eq]
    exact ne_of_gt (normalGram_pos_on_stratum data alpha hx)
  calc
    b = 1 * b := by ring
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha]
    _ = a⁻¹ * (a * b) := by ring
    _ = a⁻¹ * 1 := by rw [← hprod]
    _ = a⁻¹ := by ring
    _ = (data.normalGram x)⁻¹ := by rw [ha_eq]

/-- The preceding determinant calibration has the corresponding actual
Euclidean Hausdorff-volume identity.  Thus the reciprocal Gram factor is the
volume scaling of the inverse of the *rank-selected normal derivative*, not a
formal reciprocal attached to a chart.  This is still a linear base-point
identity: nonlinear tube rescaling and Fubini remain separate A4 obligations. -/
theorem euclideanHausdorffMeasure_image_rankSelectedNormalInverse_eq_reciprocal_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace (submersionNormalSpace data.forward x)]
    [BorelSpace (submersionNormalSpace data.forward x)]
    (s : Set ((fderiv ℝ data.forward x).toLinearMap.range)) :
    μHE[Module.finrank ℝ ((fderiv ℝ data.forward x).toLinearMap.range)]
        ((rankSelectedNormalRestrictionEquiv data.forward x).symm '' s) =
      ENNReal.ofReal ((data.normalGram x)⁻¹) * volume s := by
  change μHE[Module.finrank ℝ ((fderiv ℝ data.forward x).toLinearMap.range)]
      ((rankSelectedNormalRestrictionEquiv data.forward x).symm.toContinuousLinearMap.toLinearMap '' s) =
    ENNReal.ofReal ((data.normalGram x)⁻¹) * volume s
  rw [LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  rw [normDet_rankSelectedNormalRestrictionEquiv_symm_eq_reciprocal_normalGram data alpha hx]

end

end VPSP.P2NSRSNormalInverseVolume

#print axioms VPSP.P2NSRSNormalInverseVolume.normDet_rankSelectedNormalRestrictionEquiv_symm_eq_reciprocal_normalGram
#print axioms VPSP.P2NSRSNormalInverseVolume.euclideanHausdorffMeasure_image_rankSelectedNormalInverse_eq_reciprocal_normalGram
