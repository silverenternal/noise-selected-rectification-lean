import Research.NoiseSelectedRectification.P1DerivativeLinkedEnergyAtlasCertificate

/-!
# Derivative-linked physical-atlas bridge

This is a small but non-vacuous structural interface between the actual
nonlinear residual derivative and the global atlas budget.  It does not turn
local change-of-variables limits or trace reassembly into consequences of a
`C¹` assumption; those inputs belong to the certified posterior-law theorem.
What it does prove is that every normal scale used by the intrinsic global
budget is the physical `sqrt(det(Df Df*))` scale of the same residual map.
-/

namespace VPSP.P1DerivativeLinkedPhysicalAtlasBridge

open VPSP.P1DerivativeLinkedEnergyAtlasCertificate
open VPSP.P1DerivativeLinkedEnergyAtlasCertificate.DerivativeLinkedEnergyAtlasCertificate
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1FiniteOutputNormalGram
open VPSP.P1GeneralFiniteNormalUniformTightness
open VPSP.P1IntrinsicEnergyAtlasCertificate
open VPSP.P1IntrinsicEnergyAtlasCertificate.IntrinsicEnergyAtlasGeometryCertificate

noncomputable section

/-- A derivative-linked certificate has strictly positive physical normal
Gram factor at every real chart basepoint. -/
theorem physicalNormalGram_pos {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    0 < normalJacobianFactor geometry.data i := by
  rw [certificate.normalJacobianFactor_eq_submersionResidualGramJacobian i]
  exact certificate.submersionResidualGramJacobian_pos_at_chartBasepoint i

/-- The global tail and each local physical Gram identity are derived from
one certificate about the same residual map.  This is the precise reusable
output used before applying the separate posterior reassembly theorem. -/
theorem derivativeLinkedPhysicalAtlas_global_package {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) :
    UniformRescaledAllocatedAtlasTail geometry.data ∧
      (∀ i, 0 < normalJacobianFactor geometry.data i) ∧
      (∀ i, normalJacobianFactor geometry.data i =
        submersionResidualGramJacobian certificate.f (certificate.chartBasepoint i)) := by
  refine ⟨geometry.uniformRescaledAllocatedAtlasTail, ?_, ?_⟩
  · intro i
    exact physicalNormalGram_pos certificate i
  · intro i
    exact certificate.normalJacobianFactor_eq_submersionResidualGramJacobian i

end

end VPSP.P1DerivativeLinkedPhysicalAtlasBridge

#print axioms VPSP.P1DerivativeLinkedPhysicalAtlasBridge.physicalNormalGram_pos
#print axioms VPSP.P1DerivativeLinkedPhysicalAtlasBridge.derivativeLinkedPhysicalAtlas_global_package
