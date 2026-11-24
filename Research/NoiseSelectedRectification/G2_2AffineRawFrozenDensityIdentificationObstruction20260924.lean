import Research.NoiseSelectedRectification.G2_2AffinePhysicalRectangle20260923

/-!
# Raw affine envelope does not identify a frozen-Haar density

The raw affine rectangle and its coupled density are a separate physical-model
object.  This small kernel-checked countermodel records one exact limitation
of the available analytic certificate: a normal-times-base envelope does not
determine the density that it bounds.  Consequently it cannot identify that
raw density with the `frozenHaarPulledProductDensity` used by the canonical
finite-linear COV interface.  Such an identification needs an actual common
coordinate source, a pullback equality, and the canonical-cell/cylinder
hypotheses of that interface.
-/
namespace VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924

open scoped ENNReal
open VPSP.G2_2AffineCoupledNormalEnvelope20260923

noncomputable section

/-- A second density on the same raw coordinate type.  It obeys exactly the
same normal-times-base upper envelope as the coupled density, but it is not
the coupled density. -/
def zeroEnvelopeCompatibleDensity : ℝ × ℝ → ℝ≥0∞ := fun _ => 0

theorem zeroEnvelopeCompatibleDensity_le_product_envelope (p : ℝ × ℝ) :
    zeroEnvelopeCompatibleDensity p ≤ affineNormalEnvelope p.1 * affineBaseWeight p.2 := by
  simp [zeroEnvelopeCompatibleDensity]

theorem affineCoupledDensity_zero_zero_eq_one :
    affineCoupledDensity 0 0 = 1 := by
  simp [affineCoupledDensity]

theorem zeroEnvelopeCompatibleDensity_ne_affineCoupledDensity :
    zeroEnvelopeCompatibleDensity ≠ fun p => affineCoupledDensity p.1 p.2 := by
  intro h
  have hzero := congrFun h (0, 0)
  rw [affineCoupledDensity_zero_zero_eq_one] at hzero
  simp [zeroEnvelopeCompatibleDensity] at hzero

/-- Pointwise envelope information alone cannot identify a density, even when
both candidates live on the same literal `(normal,tangent)` coordinate space.
This is the logical obstruction relevant to the raw affine certificate: the
missing frozen-Haar equality is genuine data, not an algebraic consequence of
square completion. -/
theorem normal_tangent_envelope_does_not_identify_density :
    ¬ ∀ W : ℝ × ℝ → ℝ≥0∞,
      (∀ p, W p ≤ affineNormalEnvelope p.1 * affineBaseWeight p.2) →
      W = fun p => affineCoupledDensity p.1 p.2 := by
  intro h
  exact zeroEnvelopeCompatibleDensity_ne_affineCoupledDensity
    (h zeroEnvelopeCompatibleDensity zeroEnvelopeCompatibleDensity_le_product_envelope)

end
end VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924

#print axioms VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924.zeroEnvelopeCompatibleDensity_le_product_envelope
#print axioms VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924.affineCoupledDensity_zero_zero_eq_one
#print axioms VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924.zeroEnvelopeCompatibleDensity_ne_affineCoupledDensity
#print axioms VPSP.G2_2AffineRawFrozenDensityIdentificationObstruction20260924.normal_tangent_envelope_does_not_identify_density
