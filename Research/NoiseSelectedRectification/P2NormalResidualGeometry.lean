import Research.NoiseSelectedRectification.P1QuadraticNormalEnvelope

/-!
# Quantitative local normal residual geometry

This is the local P2-G0 component supplied by an actual normal-offset
calculation.  It packages a residual in normal coordinates, its true linear
part, and its quantified quadratic remainder.  The usable radius is derived,
not supplied independently, and the lower bound is for the nonlinear
residual itself.

It is intentionally local: constructing these data from a finite-dimensional
fibre and proving their measurable variation remains the P2-G1 task.
-/

namespace VPSP.P2NormalResidualGeometry

open VPSP.P1QuadraticNormalEnvelope

noncomputable section

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup G]

/-- Quantitative normal residual data at one literal fibre point, expressed
in actual normal-offset coordinates.  `residual` is the nonlinear residual
after subtracting its target value; `linearPart` is its actual normal
derivative, not a surrogate scoring map. -/
structure NormalResidualLinearization where
  residual : E → G
  linearPart : E → G
  geometricRadius : ℝ
  normalScale : ℝ
  curvature : ℝ
  geometricRadius_pos : 0 < geometricRadius
  normalScale_pos : 0 < normalScale
  curvature_nonneg : 0 ≤ curvature
  linear_lower : ∀ v : E, normalScale * ‖v‖ ≤ ‖linearPart v‖
  quadratic_remainder : ∀ v : E,
    ‖residual v - linearPart v‖ ≤ curvature * ‖v‖ ^ 2

namespace NormalResidualLinearization

/-- The only admissible P2 usable radius: it simultaneously respects the
geometric normal window and the scale-curvature cancellation threshold. -/
def usableRadius (data : NormalResidualLinearization (E := E) (G := G)) : ℝ :=
  effectiveNormalRadius data.geometricRadius data.normalScale data.curvature

theorem usableRadius_pos (data : NormalResidualLinearization (E := E) (G := G)) :
    0 < data.usableRadius :=
  effectiveNormalRadius_pos data.geometricRadius_pos data.normalScale_pos data.curvature_nonneg

theorem usableRadius_le_geometricRadius
    (data : NormalResidualLinearization (E := E) (G := G)) :
    data.usableRadius ≤ data.geometricRadius :=
  effectiveNormalRadius_le_geometricRadius _ _ _

theorem usableRadius_inv_le_coupled_cost
    (data : NormalResidualLinearization (E := E) (G := G)) :
    data.usableRadius⁻¹ ≤ data.geometricRadius⁻¹ +
      2 * (data.curvature + 1) / data.normalScale :=
  effectiveNormalRadius_inv_le_coupledCost data.geometricRadius_pos
    data.normalScale_pos data.curvature_nonneg

/-- The nonlinear residual retains half of its normal scale throughout the
derived usable window. -/
theorem nonlinear_norm_lower_on_usable
    (data : NormalResidualLinearization (E := E) (G := G)) {v : E}
    (hv : ‖v‖ ≤ data.usableRadius) :
    (data.normalScale / 2) * ‖v‖ ≤ ‖data.residual v‖ := by
  apply norm_lower_of_linear_scale_and_quadratic_remainder
    data.residual data.linearPart data.normalScale data.curvature v
    data.normalScale_pos data.curvature_nonneg
  · exact data.linear_lower v
  · exact data.quadratic_remainder v
  · exact hv.trans (effectiveNormalRadius_le_quadraticScale _ _ _)

/-- The real Gaussian likelihood of the nonlinear residual has the required
normal-coordinate envelope on that same derived window. -/
theorem nonlinear_gaussian_likelihood_le_on_usable
    (data : NormalResidualLinearization (E := E) (G := G)) {epsilon : ℝ} {v : E}
    (hepsilon : 0 < epsilon) (hv : ‖v‖ ≤ data.usableRadius) :
    Real.exp (-(‖data.residual v‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      Real.exp (-(((data.normalScale / 2) * ‖v‖) ^ 2) / (2 * epsilon ^ 2)) := by
  apply gaussian_likelihood_le_of_linear_scale_and_quadratic_remainder
    data.residual data.linearPart data.normalScale data.curvature epsilon v
    data.normalScale_pos data.curvature_nonneg hepsilon
  · exact data.linear_lower v
  · exact data.quadratic_remainder v
  · exact hv.trans (effectiveNormalRadius_le_quadraticScale _ _ _)

end NormalResidualLinearization

end

end VPSP.P2NormalResidualGeometry

#print axioms VPSP.P2NormalResidualGeometry.NormalResidualLinearization.nonlinear_norm_lower_on_usable
#print axioms VPSP.P2NormalResidualGeometry.NormalResidualLinearization.nonlinear_gaussian_likelihood_le_on_usable
