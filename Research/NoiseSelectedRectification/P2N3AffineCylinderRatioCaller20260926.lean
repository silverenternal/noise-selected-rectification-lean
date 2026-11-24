import Research.NoiseSelectedRectification.N1AffineNormalizedPhysicalCylinderExhaustion20260924
import Research.NoiseSelectedRectification.P2N3FixedCellNormalizedRemainderBridge20260925

/-!
# Conditional affine physical-cylinder ratio caller

This is the strict affine calibration caller for N3.  It identifies the full
set with the literal fixed-centre cylinder, but leaves the selected-set
decomposition, rescaled remainder estimates, and non-zero denominator as
explicit hypotheses.  The exhaustion theorem in N1 concerns the radius
parameter `R`; it does not by itself provide any of these small-noise
(`ε → 0`) hypotheses.
-/

namespace VPSP.P2N3AffineCylinderRatioCaller20260926

open Filter MeasureTheory Set Topology
open VPSP.N1AffineNormalizedPhysicalCylinderExhaustion20260924
open VPSP.P2N3FixedCellNormalizedRemainderBridge20260925
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

theorem tendsto_affine_cylinder_selected_ratio_of_remainder
    (q : affineSheetPlaneStratum ()) (R : ℝ) (A : Set Plane)
    (num den : ℝ → Plane → ℝ) (scale : ℝ → ℝ)
    (L D : ℝ) {l : Filter ℝ}
    (_hR : 0 ≤ R)
    (hAmeas : MeasurableSet A)
    (hAin : A ⊆ affineFixedCentreFullCylinder q R)
    (hnumA : ∀ ε : ℝ, IntegrableOn (num ε) A volume)
    (hnumR : ∀ ε : ℝ, IntegrableOn (num ε)
      (affineFixedCentreFullCylinder q R \ A) volume)
    (hdenA : ∀ ε : ℝ, IntegrableOn (den ε) A volume)
    (hdenR : ∀ ε : ℝ, IntegrableOn (den ε)
      (affineFixedCentreFullCylinder q R \ A) volume)
    (hnumFull : Tendsto (fun ε =>
      (∫ x in affineFixedCentreFullCylinder q R, num ε x ∂volume) /
        scale ε) l (𝓝 L))
    (hdenFull : Tendsto (fun ε =>
      (∫ x in affineFixedCentreFullCylinder q R, den ε x ∂volume) /
        scale ε) l (𝓝 D))
    (hnumRem : Tendsto (fun ε =>
      (∫ x in affineFixedCentreFullCylinder q R \ A, num ε x ∂volume) /
        scale ε) l (𝓝 0))
    (hdenRem : Tendsto (fun ε =>
      (∫ x in affineFixedCentreFullCylinder q R \ A, den ε x ∂volume) /
        scale ε) l (𝓝 0))
    (hscale : ∀ᶠ ε in l, scale ε ≠ 0) (hD : D ≠ 0) :
    Tendsto (fun ε =>
      (∫ x in A, num ε x ∂volume) /
        (∫ x in A, den ε x ∂volume)) l (𝓝 (L / D)) := by
  apply tendsto_setIntegral_ratio_of_subset
      (affineFixedCentreFullCylinder q R) A num den scale L D
  · exact (measurableSet_affineFixedCentreFullCylinder q R)
  · exact hAmeas
  · exact hAin
  · exact hnumA
  · exact hnumR
  · exact hdenA
  · exact hdenR
  · exact hnumFull
  · exact hdenFull
  · exact hnumRem
  · exact hdenRem
  · exact hscale
  · exact hD

end
end VPSP.P2N3AffineCylinderRatioCaller20260926

#print axioms VPSP.P2N3AffineCylinderRatioCaller20260926.tendsto_affine_cylinder_selected_ratio_of_remainder
