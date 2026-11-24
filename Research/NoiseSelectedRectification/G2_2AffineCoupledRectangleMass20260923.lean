import Research.NoiseSelectedRectification.G2_2AffineCoupledRectangleCertificate20260923
import Research.NoiseSelectedRectification.P2ProductSectionDomination

/-!
# Finite product-mass composition for the affine coupled rectangle

The three quantitative components of the affine rectangle certificate compose
through the generic Tonelli domination atom into a literal finite product-volume
mass bound.  This is a finite coordinate-model result only.
-/
namespace VPSP.G2_2AffineCoupledRectangleMass20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineCoupledRectangleCertificate20260923
open VPSP.P2ProductSectionDomination

noncomputable section

private theorem measurable_affineNormalEnvelope : Measurable affineNormalEnvelope := by
  unfold affineNormalEnvelope
  fun_prop

private theorem measurable_affineBaseWeight : Measurable affineBaseWeight := by
  unfold affineBaseWeight
  exact measurable_const

/-- The explicit coupled affine Gaussian has finite product-volume mass on
`[-R,R] × [-S,S]`, bounded using precisely the coupled envelope, normal bound,
and literal tangent-base integral from `affine_coupled_rectangle_certificate`. -/
theorem lintegral_affineCoupledDensity_rectangle_le
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫⁻ p in Icc (-R) R ×ˢ Icc (-S) S, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume) ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * S) := by
  obtain ⟨henvelope, hnormal, hbase⟩ :=
    affine_coupled_rectangle_certificate R S hR hS
  calc
    ∫⁻ p in Icc (-R) R ×ˢ Icc (-S) S, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume) ≤
        (∫⁻ a in Icc (-R) R, affineNormalEnvelope a ∂volume) *
          (∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume) := by
      exact lintegral_sectionControlled_le_productEnvelope
        (Icc (-R) R ×ˢ Icc (-S) S) (Icc (-R) R) (Icc (-S) S)
        measurableSet_Icc measurableSet_Icc (by rfl) (Function.uncurry affineCoupledDensity)
        affineNormalEnvelope affineBaseWeight henvelope
        measurable_affineNormalEnvelope measurable_affineBaseWeight
    _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * S) := by
      rw [hbase]
      exact mul_le_mul_left hnormal _


/-- The preceding rectangle bound in the single explicit scalar form `4RS`. -/
theorem lintegral_affineCoupledDensity_rectangle_le_four_mul
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫⁻ p in Icc (-R) R ×ˢ Icc (-S) S, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal (4 * R * S) := by
  calc
    ∫⁻ p in Icc (-R) R ×ˢ Icc (-S) S, affineCoupledDensity p.1 p.2 ∂
        ((volume : Measure ℝ).prod volume) ≤
        ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * S) :=
      lintegral_affineCoupledDensity_rectangle_le R S hR hS
    _ = ENNReal.ofReal (4 * R * S) := by
      rw [← ENNReal.ofReal_mul (by nlinarith)]
      congr 1
      ring

end
end VPSP.G2_2AffineCoupledRectangleMass20260923

#print axioms VPSP.G2_2AffineCoupledRectangleMass20260923.lintegral_affineCoupledDensity_rectangle_le
#print axioms VPSP.G2_2AffineCoupledRectangleMass20260923.lintegral_affineCoupledDensity_rectangle_le_four_mul
