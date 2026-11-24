import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

/-!
# Normal-to-physical COV majorant adapter

This is the narrow transport interface needed after the normal-rescaled
cell-integral estimate.  It consumes an already verified same-cell COV
identity and a pullback majorant, and transfers the estimate to the physical
image.  It does not assert that an NSR allocation cell is a COV image, nor
does it manufacture a Jacobian bound.
-/

namespace VPSP.P2NSRSNormalPhysicalCOVMajorant

open MeasureTheory Set

noncomputable section

/-- A same-cell COV identity plus an integrable pullback majorant transfers a
scalar likelihood bound from product/normal coordinates to the physical image.
The caller must supply the literal COV identity and the Jacobian-weighted
majorant; this keeps chart transport and normal-tail control explicit. -/
theorem integralOn_physical_image_le_pullback_majorant_of_cov
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace X] [MeasureSpace Y]
    {C : Set X} (Xi : X → Y) (e : Y ≃L[ℝ] X)
    (g : Y → ℝ) (H : Y → ℝ)
    (hcov : (∫ z in Xi '' C, g z) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)))
    (hIntPull : IntegrableOn
      (fun w : Y => |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)))
      (e ⁻¹' C) volume)
    (hIntH : IntegrableOn H (e ⁻¹' C) volume)
    (hdom : ∀ᵐ w ∂volume.restrict (e ⁻¹' C),
      |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)) ≤ H w) :
    ∫ z in Xi '' C, g z ≤ ∫ w in e ⁻¹' C, H w := by
  rw [hcov]
  exact integral_mono_ae hIntPull hIntH hdom

/-- The bounded-test version uses the same physical image, COV map, and
Jacobian majorant as the evidence version.  Keeping it as a separate theorem
prevents numerator and denominator transports from silently drifting apart. -/
theorem integralOn_physical_image_test_mul_le_pullback_majorant_of_cov
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace X] [MeasureSpace Y]
    {C : Set X} (Xi : X → Y) (e : Y ≃L[ℝ] X)
    (g test : Y → ℝ) (H : Y → ℝ)
    (hcov : (∫ z in Xi '' C, test z * g z) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          (test (Xi (e w)) * g (Xi (e w))))
    (hIntPull : IntegrableOn
      (fun w : Y => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        (test (Xi (e w)) * g (Xi (e w))))
      (e ⁻¹' C) volume)
    (hIntH : IntegrableOn H (e ⁻¹' C) volume)
    (hdom : ∀ᵐ w ∂volume.restrict (e ⁻¹' C),
      |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          (test (Xi (e w)) * g (Xi (e w))) ≤ H w) :
    ∫ z in Xi '' C, test z * g z ≤ ∫ w in e ⁻¹' C, H w := by
  rw [hcov]
  exact integral_mono_ae hIntPull hIntH hdom

end

end VPSP.P2NSRSNormalPhysicalCOVMajorant

#print axioms VPSP.P2NSRSNormalPhysicalCOVMajorant.integralOn_physical_image_le_pullback_majorant_of_cov
#print axioms VPSP.P2NSRSNormalPhysicalCOVMajorant.integralOn_physical_image_test_mul_le_pullback_majorant_of_cov
