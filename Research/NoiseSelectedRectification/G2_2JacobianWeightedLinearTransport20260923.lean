import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Jacobian-weighted linear transport for G2-2

A continuous linear equivalence on one fixed finite-dimensional Euclidean
ambient space transports Lebesgue volume only after multiplication by its
absolute determinant.  This atom states the restricted-measure form supplied
by Mathlib's change-of-variables theorem.  It does **not** identify volumes on
two differently typed normal×tangent coordinate spaces; that calibration is a
separate obligation.
-/

namespace VPSP.G2_2JacobianWeightedLinearTransport20260923

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A linear coordinate change maps its Jacobian-weighted restricted volume
exactly to volume restricted to the image.  The determinant is deliberately
retained: replacing the weighted source measure by `volume.restrict C` is
valid only under an additional unit-Jacobian calibration. -/
theorem map_withDensity_abs_det_linearEquiv_restrict_eq_restrict_image
    (e : E ≃L[ℝ] E) (C : Set E) (hC : MeasurableSet C) :
    Measure.map e ((volume.restrict C).withDensity fun _ =>
      ENNReal.ofReal |(e.toContinuousLinearMap.det)|) =
      volume.restrict (e '' C) := by
  exact MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar (f := e)
    (f' := fun _ => e.toContinuousLinearMap) volume hC.nullMeasurableSet
    (fun x _ => e.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn

/-- The same identity written as a nonnegative integral change-of-variables
formula. -/
theorem lintegral_image_eq_lintegral_abs_det_linearEquiv_mul
    (e : E ≃L[ℝ] E) (C : Set E) (hC : MeasurableSet C)
    (g : E → ℝ≥0∞) :
    ∫⁻ y in e '' C, g y ∂volume =
      ∫⁻ x in C, ENNReal.ofReal |(e.toContinuousLinearMap.det)| * g (e x) ∂volume := by
  exact MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := e)
    (f' := fun _ => e.toContinuousLinearMap) volume hC
    (fun x _ => e.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn g

end
end VPSP.G2_2JacobianWeightedLinearTransport20260923

#print axioms VPSP.G2_2JacobianWeightedLinearTransport20260923.map_withDensity_abs_det_linearEquiv_restrict_eq_restrict_image
#print axioms VPSP.G2_2JacobianWeightedLinearTransport20260923.lintegral_image_eq_lintegral_abs_det_linearEquiv_mul

namespace VPSP.G2_2JacobianWeightedLinearTransport20260923

open MeasureTheory Set

noncomputable section

/-- Across two differently typed finite-dimensional coordinate spaces, the
always-valid reference measure is the pushforward `Measure.map e volume`.
Identifying that calibrated measure with a chosen normal×tangent product
measure is exactly the remaining G2-2 Jacobian-calibration obligation. -/
theorem map_restrict_eq_calibratedCoordinateVolume_restrict_image
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (C : Set E) (hC : MeasurableSet C) :
    Measure.map e (volume.restrict C) =
      (Measure.map e volume).restrict (e '' C) := by
  let me : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  symm
  calc
    (Measure.map e volume).restrict (e '' C) =
        Measure.map e (volume.restrict (e ⁻¹' (e '' C))) := by
      simpa [me] using
        (Measure.restrict_map me.measurable
          (me.measurableEmbedding.measurableSet_image.mpr hC))
    _ = Measure.map e (volume.restrict C) := by
      have hpre : e ⁻¹' (e '' C) = C := by
        ext x
        constructor
        · rintro ⟨y, hy, hxy⟩
          simpa [e.injective hxy.symm] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [hpre]

/-- Once a normal×tangent product measure is calibrated to the actual
pushforward volume, its restricted-cell transport is automatic.  The equality
`hcalibration` is substantive: it is where the determinant/Radon--Nikodym
factor of the G2-2 derivative equivalence must be proved. -/
theorem map_restrict_eq_product_restrict_image_of_volume_calibration
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (κ : Measure F) (C : Set E) (hC : MeasurableSet C)
    (hcalibration : Measure.map e volume = κ) :
    Measure.map e (volume.restrict C) = κ.restrict (e '' C) := by
  rw [map_restrict_eq_calibratedCoordinateVolume_restrict_image e C hC,
    hcalibration]

end
end VPSP.G2_2JacobianWeightedLinearTransport20260923

#print axioms VPSP.G2_2JacobianWeightedLinearTransport20260923.map_restrict_eq_calibratedCoordinateVolume_restrict_image
#print axioms VPSP.G2_2JacobianWeightedLinearTransport20260923.map_restrict_eq_product_restrict_image_of_volume_calibration
