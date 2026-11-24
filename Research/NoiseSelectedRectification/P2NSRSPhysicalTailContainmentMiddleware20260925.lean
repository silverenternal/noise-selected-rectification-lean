import Research.NoiseSelectedRectification.P2NSRSNormalPhysicalCOVMajorant20260925

/-!
# Conditional physical-tail transfer

This file records the exact extra geometric input needed to turn a normal
closed-ball tail into a physical allocation tail: physical-tail containment
in the image of the normal-coordinate tail.  The statement is conditional on
that containment and on the same-cell COV/Jacobian majorant; it does not infer
containment for a disjointified allocation.
-/

namespace VPSP.P2NSRSPhysicalTailContainmentMiddleware

open MeasureTheory Set
open VPSP.P2NSRSNormalPhysicalCOVMajorant

noncomputable section

/-- If a physical tail is contained in the image of a coordinate tail, then a
same-cell COV majorant transfers its integral bound to that physical tail. -/
theorem integralOn_physical_tail_le_coordinate_tail_majorant_of_containment
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace X] [MeasureSpace Y]
    {A : Set Y} {C : Set X} (Xi : X → Y) (e : Y ≃L[ℝ] X)
    (g H : Y → ℝ)
    (hA : A ⊆ Xi '' C)
    (hNonneg : 0 ≤ᵐ[volume.restrict (Xi '' C)] g)
    (hIntImage : IntegrableOn g (Xi '' C) volume)
    (hcov : (∫ z in Xi '' C, g z) =
      ∫ w in e ⁻¹' C,
        |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)))
    (hIntPull : IntegrableOn
      (fun w : Y => |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)))
      (e ⁻¹' C) volume)
    (hIntH : IntegrableOn H (e ⁻¹' C) volume)
    (hdom : ∀ᵐ w ∂volume.restrict (e ⁻¹' C),
      |(fderiv ℝ (fun v => Xi (e v)) w).det| * g (Xi (e w)) ≤ H w) :
    ∫ z in A, g z ≤ ∫ w in e ⁻¹' C, H w := by
  have hsubset : A ≤ᵐ[volume] Xi '' C :=
    Filter.Eventually.of_forall (fun z hz => hA hz)
  have hA_le_image : ∫ z in A, g z ≤ ∫ z in Xi '' C, g z :=
    setIntegral_mono_set hIntImage hNonneg hsubset
  have hImage_le_pull : ∫ z in Xi '' C, g z ≤ ∫ w in e ⁻¹' C, H w :=
    integralOn_physical_image_le_pullback_majorant_of_cov Xi e g H
      hcov hIntPull hIntH hdom
  exact hA_le_image.trans hImage_le_pull

end

end VPSP.P2NSRSPhysicalTailContainmentMiddleware

#print axioms VPSP.P2NSRSPhysicalTailContainmentMiddleware.integralOn_physical_tail_le_coordinate_tail_majorant_of_containment
