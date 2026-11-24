import Research.NoiseSelectedRectification.P2LinearProductRescaling
import Research.NoiseSelectedRectification.P2LinearNormalGaussianMass
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity
import Research.NoiseSelectedRectification.P2NSRSOwnedLocalCOVCell

namespace VPSP.P2LinearProductHaarNormDet

open MeasureTheory Set
open VPSP.P1RectangularNormalGram VPSP.P2LinearNormalGaussianMass
open VPSP.P2LinearProductRescaling

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

theorem linearProductHaarFactor_eq_inv_normalGram
    (e : E ≃L[ℝ] WithLp 2 (A × T)) :
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ) =
      (normalGramFactor e.toContinuousLinearMap)⁻¹ := by
  let g : A × T → ℝ := fun p => Real.exp (-‖WithLp.toLp 2 p‖ ^ 2 / 2)
  have hg : (∫ p : A × T, g p ∂((volume : Measure A).prod volume)) =
      (2 * Real.pi) ^ ((Module.finrank ℝ (WithLp 2 (A × T)) : ℝ) / 2) := by
    have h := (WithLp.volume_preserving_toLp A T).integral_comp
      (MeasurableEquiv.toLp 2 (A × T)).measurableEmbedding
      (fun p : WithLp 2 (A × T) => Real.exp (-‖p‖ ^ 2 / 2))
    exact h.trans integral_standardGaussian
  have h := setIntegral_preimage_linearProduct
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) Set.univ g
  simp only [preimage_univ, Measure.restrict_univ] at h
  have hfun : (fun w => g ((e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) w)) =
      fun w => Real.exp (-‖e w‖ ^ 2 / 2) := by
    funext w
    rfl
  have hgauss : (∫ w : E, Real.exp (-‖e w‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) / normalGramFactor e.toContinuousLinearMap :=
    integral_gaussian_injective e.toContinuousLinearMap e.injective
  rw [hfun, hg, hgauss] at h
  rw [e.toLinearEquiv.finrank_eq] at h
  have hmass : (2 * Real.pi) ^ ((Module.finrank ℝ (WithLp 2 (A × T)) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _).ne'
  apply mul_right_cancel₀ hmass
  simpa only [div_eq_mul_inv, mul_comm] using h.symm

theorem haarFactor_mul_abs_det_comp_eq_normalGram
    (e : E ≃L[ℝ] WithLp 2 (A × T)) (D : WithLp 2 (A × T) →L[ℝ] E) :
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ) *
      |(D.comp e.toContinuousLinearMap).det| = normalGramFactor D := by
  rw [linearProductHaarFactor_eq_inv_normalGram, ← normalGramFactor_eq_abs_det_square]
  have hm := LinearMap.normDet_comp_of_finrank_eq e.toLinearMap D.toLinearMap e.toLinearEquiv.finrank_eq
  change (normalGramFactor e.toContinuousLinearMap)⁻¹ *
    (D.toLinearMap.comp e.toLinearMap).normDet = normalGramFactor D
  rw [hm]
  have he : normalGramFactor e.toContinuousLinearMap ≠ 0 :=
    (normalGramFactor_pos_of_injective _ e.injective).ne'
  change (normalGramFactor e.toContinuousLinearMap)⁻¹ *
    (normalGramFactor D * normalGramFactor e.toContinuousLinearMap) = normalGramFactor D
  field_simp

theorem haarFactor_mul_abs_det_fderiv_comp_eq_normalGram
    (e : E ≃L[ℝ] WithLp 2 (A × T))
    (Xi : WithLp 2 (A × T) → E) (q : WithLp 2 (A × T))
    (hXi : DifferentiableAt ℝ Xi q) :
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ) *
      |(fderiv ℝ (fun w => Xi (e w)) (e.symm q)).det| =
        normalGramFactor (fderiv ℝ Xi q) := by
  have hcomp : HasFDerivAt (fun w => Xi (e w))
      ((fderiv ℝ Xi q).comp e.toContinuousLinearMap) (e.symm q) := by
    have hXi' : HasFDerivAt Xi (fderiv ℝ Xi q) (e (e.symm q)) := by
      simpa only [e.apply_symm_apply] using hXi.hasFDerivAt
    exact hXi'.comp (e.symm q) e.hasFDerivAt
  rw [hcomp.fderiv]
  exact haarFactor_mul_abs_det_comp_eq_normalGram e _

open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate

/-- The actual Euclidean inverse chart has no residual ambientization
factor at a `C¹` point. The remaining factor is its intrinsic normal Gram. -/
theorem actualInverse_haarFactor_mul_abs_det_eq_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hXi : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      |(fderiv ℝ (fun w => Xi (e w)) (e.symm q)).det| =
        normalGramFactor (fderiv ℝ Xi q) := by
  exact haarFactor_mul_abs_det_fderiv_comp_eq_normalGram _ _ q
    hXi.differentiableAt_one

open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSEuclideanInverseRegularity

/-- On an actual owned Euclidean ball, the normalization is derived solely
from the clean geometry and stratum ownership. -/
theorem exists_owned_ball_actualInverse_haarFactor_mul_abs_det_eq_normalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let q0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Metric.ball q0 r,
      (linearProductHaarFactor (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
        |(fderiv ℝ (fun w => Xi (e w)) (e.symm q)).det| =
          normalGramFactor (fderiv ℝ Xi q) := by
  obtain ⟨r, hr, _, hC1⟩ := exists_owned_euclideanLocalInverseC1Ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  exact ⟨r, hr, fun q hq =>
    actualInverse_haarFactor_mul_abs_det_eq_normalGram data hclean x q (hC1 q hq).2.1⟩

#print axioms linearProductHaarFactor_eq_inv_normalGram
#print axioms haarFactor_mul_abs_det_comp_eq_normalGram
#print axioms haarFactor_mul_abs_det_fderiv_comp_eq_normalGram
#print axioms actualInverse_haarFactor_mul_abs_det_eq_normalGram
#print axioms exists_owned_ball_actualInverse_haarFactor_mul_abs_det_eq_normalGram

end
end VPSP.P2LinearProductHaarNormDet
