import Research.NoiseSelectedRectification.G2_2AffineCoupledNormalEnvelope20260923

/-!
# Finite rectangular certificate for the affine coupled Gaussian

This is the finite-base companion to the normal-envelope atom.  It supplies
the literal base integral required by the coupled normal-tube interface for
the affine two-coordinate model.  It remains a model certificate: no
canonical NSR-S allocation or nonlinear inverse-coordinate identification is
claimed here.
-/
namespace VPSP.G2_2AffineCoupledRectangleCertificate20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffineCoupledNormalEnvelope20260923

noncomputable section

/-- The constant base factor has its exact finite mass on the literal tangent
interval. -/
theorem lintegral_affineBaseWeight_Icc (S : ℝ) (_hS : 0 ≤ S) :
    ∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume = ENNReal.ofReal (2 * S) := by
  calc
    ∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume =
        ∫⁻ _t in Icc (-S) S, (1 : ℝ≥0∞) ∂volume := by
      rfl
    _ = volume (Icc (-S) S) := by simp
    _ = ENNReal.ofReal (2 * S) := by
      rw [Real.volume_Icc]
      congr 1
      ring

/-- A finite normal-by-tangent rectangle carries all three quantitative inputs
of the product-envelope route: the pointwise coupled bound, a normal bound,
and the exact base mass. -/
theorem affine_coupled_rectangle_certificate
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (∀ p : ℝ × ℝ, p ∈ Icc (-R) R ×ˢ Icc (-S) S →
      affineCoupledDensity p.1 p.2 ≤ affineNormalEnvelope p.1 * affineBaseWeight p.2) ∧
    (∫⁻ a in Icc (-R) R, affineNormalEnvelope a ∂volume ≤ ENNReal.ofReal (2 * R)) ∧
    (∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume = ENNReal.ofReal (2 * S)) := by
  refine ⟨?_, lintegral_affineNormalEnvelope_Icc_le R hR,
    lintegral_affineBaseWeight_Icc S hS⟩
  intro p hp
  exact affineCoupledDensity_le_product_envelope p.1 p.2

end
end VPSP.G2_2AffineCoupledRectangleCertificate20260923

#print axioms VPSP.G2_2AffineCoupledRectangleCertificate20260923.lintegral_affineBaseWeight_Icc
#print axioms VPSP.G2_2AffineCoupledRectangleCertificate20260923.affine_coupled_rectangle_certificate
