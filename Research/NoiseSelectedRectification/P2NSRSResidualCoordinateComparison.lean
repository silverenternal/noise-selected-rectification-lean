import Research.NoiseSelectedRectification.P2NSRSDerivedLocalGeometry
import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility

/-!
# Literal residual versus linear normal coordinate

This is the first analytic atom of the ambient-COV route.  At a literal
stratum base the true residual is its derivative-linearized normal term plus
the already F-derived Taylor error.  The consequent norm comparison is exact
and uses no chart, coarea theorem, or posterior assumption.  Later Gaussian
kernel comparisons must consume this statement together with the promoted
closed-grid certificate; they may not introduce a second remainder.
-/

namespace VPSP.P2NSRSResidualCoordinateComparison

open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSDerivedLocalGeometry

noncomputable section

/-- On the exact target fibre, the literal residual is the derivative-linear
term plus its exact Taylor error. -/
theorem residual_eq_linear_add_taylorError_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (z : NSRSAmbient d) :
    data.residual z = fderiv ℝ data.forward x (z - x) + residualTaylorError data x z := by
  have hzero : data.residual x = 0 := by
    unfold NSRSFibreSkeleton.residual
    rw [forward_eq_target_of_mem_stratum data alpha hx]
    simp
  unfold residualTaylorError
  rw [hzero]
  abel

/-- The error in residual norm is bounded by the norm of the same Taylor
remainder.  This is the stable scalar comparison used before exponentiating
Gaussian kernels. -/
theorem abs_norm_residual_sub_norm_linear_le_taylorError_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (z : NSRSAmbient d) :
    |‖data.residual z‖ - ‖fderiv ℝ data.forward x (z - x)‖| ≤
      ‖residualTaylorError data x z‖ := by
  calc
    |‖data.residual z‖ - ‖fderiv ℝ data.forward x (z - x)‖| ≤
        ‖data.residual z - fderiv ℝ data.forward x (z - x)‖ :=
      abs_norm_sub_norm_le _ _
    _ = ‖residualTaylorError data x z‖ := by
      rw [residual_eq_linear_add_taylorError_of_mem_stratum data alpha hx z]
      congr 1
      abel

/-- A certified window therefore gives the quantitative normal-coordinate
comparison required by the future pulled-back likelihood bound. -/
theorem abs_norm_residual_sub_norm_linear_le_certifiedTaylor_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    {z : NSRSAmbient d} (hz : z ∈ Metric.ball x r) :
    |‖data.residual z‖ - ‖fderiv ℝ data.forward x (z - x)‖| ≤
      K * ‖z - x‖ ^ 2 := by
  exact (abs_norm_residual_sub_norm_linear_le_taylorError_of_mem_stratum data alpha hx z).trans
    (hTaylor.2.2.2 z hz)

end

end VPSP.P2NSRSResidualCoordinateComparison

#print axioms VPSP.P2NSRSResidualCoordinateComparison.residual_eq_linear_add_taylorError_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_norm_residual_sub_norm_linear_le_certifiedTaylor_of_mem_stratum
