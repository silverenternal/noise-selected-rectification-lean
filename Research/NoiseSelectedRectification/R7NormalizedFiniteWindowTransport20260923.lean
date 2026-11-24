import Research.NoiseSelectedRectification.R7PhysicalRawSquareBranchInterchange20260923

/-!
# R7 normalized finite-window normal transport

This atom scales the already proved finite-window raw normal-skew transport by
its checked, global physical normalizer.  It is deliberately a restricted
measure equality: it does not identify a full square/sign coordinate law or a
TV limit.
-/
namespace VPSP.R7NormalizedFiniteWindowTransport20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
noncomputable section

/-- The ENNReal reciprocal of the verified positive physical normalizer. -/
def r7PhysicalNormalizerInv (L beta : ℝ) : ENNReal :=
  (ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta))⁻¹

lemma r7PhysicalNormalizerInv_ne_top (L beta : ℝ) :
    r7PhysicalNormalizerInv L beta ≠ ∞ := by
  unfold r7PhysicalNormalizerInv
  rw [ENNReal.inv_ne_top]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (scalarPhysicalIteratedNormalizer_pos L beta))

/-- The normalized physical posterior is exactly the scalar multiple of its
raw measure by the reciprocal checked normalizer. -/
theorem scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw
    (L beta : ℝ) :
    scalarPhysicalPosteriorMeasure L beta =
      r7PhysicalNormalizerInv L beta • scalarPhysicalRawMeasure L beta := by
  unfold scalarPhysicalPosteriorMeasure scalarPhysicalRawMeasure
    scalarPhysicalPosteriorDensity r7PhysicalNormalizerInv
  rw [← withDensity_smul]
  · congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos (scalarPhysicalIteratedNormalizer_pos L beta)]
    exact ENNReal.div_eq_inv_mul
  · exact (measurable_scalarPhysicalRawDensity L beta).ennreal_ofReal

/-- The named normalized physical posterior has total mass one.  This
normalizes the ambient `(x,y)` law only; it does not yet identify any
square/sign coordinate pushforward. -/
theorem scalarPhysicalPosteriorMeasure_univ (L beta : ℝ) :
    scalarPhysicalPosteriorMeasure L beta Set.univ = 1 := by
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw]
  rw [Measure.smul_apply]
  have hraw : scalarPhysicalRawMeasure L beta Set.univ =
      ENNReal.ofReal (scalarPhysicalIteratedNormalizer L beta) := by
    unfold scalarPhysicalRawMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_scalarPhysicalRawDensity L beta)
      (ae_of_all _ fun z => (scalarPhysicalRawDensity_pos L beta z).le)]
    exact congrArg ENNReal.ofReal (integral_scalarPhysicalRawDensity_eq_iterated L beta)
  rw [hraw]
  unfold r7PhysicalNormalizerInv
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr (scalarPhysicalIteratedNormalizer_pos L beta)))
    ENNReal.ofReal_ne_top

/-- Finite Borel normal-window transport for the normalized physical measure.
The target is the corresponding raw target bind scaled by the same verified
global normalizer. -/
theorem map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetBind
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalPosteriorMeasure L beta).restrict
        (r7SourceNormalWindow L beta J)) =
      r7PhysicalNormalizerInv L beta •
        (r7BaseMeasure.bind (fun x =>
          Measure.map (Prod.mk x) (r7LiteralTarget L beta J x))) := by
  rw [scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw]
  rw [Measure.restrict_smul, Measure.map_smul]
  change r7PhysicalNormalizerInv L beta •
      Measure.map (fun p : ℝ × ℝ =>
        (p.1, r7NormalScale L beta p.1 p.2))
        ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J)) = _
  rw [map_r7_raw_restrict_normal_skew_eq_target_bind L beta J hJ]

/-- The same normalized finite-window transport with the target written as
its literal product-Lebesgue joint density. -/
theorem map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetDensity
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalPosteriorMeasure L beta).restrict
        (r7SourceNormalWindow L beta J)) =
      r7PhysicalNormalizerInv L beta •
        ((volume.prod volume).withDensity (r7TargetJointDensity L beta J)) := by
  rw [map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetBind L beta J hJ]
  rw [r7_target_bind_eq_withDensity_joint L beta J hJ]

end
end VPSP.R7NormalizedFiniteWindowTransport20260923

#print axioms VPSP.R7NormalizedFiniteWindowTransport20260923.scalarPhysicalPosteriorMeasure_eq_normalizerInv_smul_raw
#print axioms VPSP.R7NormalizedFiniteWindowTransport20260923.scalarPhysicalPosteriorMeasure_univ
#print axioms VPSP.R7NormalizedFiniteWindowTransport20260923.map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetBind
#print axioms VPSP.R7NormalizedFiniteWindowTransport20260923.map_r7Normalized_normalWindow_eq_normalizerInv_smul_targetDensity
