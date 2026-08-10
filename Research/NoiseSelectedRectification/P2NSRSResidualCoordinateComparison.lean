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

/-- The first-order residual comparison propagates to the squared energy
appearing in the Gaussian likelihood.  The right-hand side is deliberately
expressed through the *same* literal Taylor error: it is the exact algebraic
input for a later normal-coordinate kernel comparison and introduces neither
an auxiliary energy remainder nor a posterior-side envelope. -/
theorem abs_sq_norm_residual_sub_sq_norm_linear_le_taylorError_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (z : NSRSAmbient d) :
    |‖data.residual z‖ ^ 2 - ‖fderiv ℝ data.forward x (z - x)‖ ^ 2| ≤
      ‖residualTaylorError data x z‖ *
        (2 * ‖fderiv ℝ data.forward x (z - x)‖ + ‖residualTaylorError data x z‖) := by
  let a : ℝ := ‖data.residual z‖
  let b : ℝ := ‖fderiv ℝ data.forward x (z - x)‖
  let e : ℝ := ‖residualTaylorError data x z‖
  have hab : |a - b| ≤ e := by
    simpa only [a, b, e] using
      abs_norm_residual_sub_norm_linear_le_taylorError_of_mem_stratum data alpha hx z
  have ha : a ≤ b + e := by
    have h := (sub_le_iff_le_add).mp (le_trans (le_abs_self (a - b)) hab)
    simpa [add_comm] using h
  have hsum : a + b ≤ 2 * b + e := by linarith
  have hnonneg : 0 ≤ a + b := by positivity
  have henonneg : 0 ≤ e := by dsimp [e]; positivity
  calc
    |‖data.residual z‖ ^ 2 - ‖fderiv ℝ data.forward x (z - x)‖ ^ 2| =
        |(a - b) * (a + b)| := by
          dsimp [a, b]
          congr 1
          ring
    _ = |a - b| * (a + b) := by rw [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ e * (a + b) := mul_le_mul_of_nonneg_right hab hnonneg
    _ ≤ e * (2 * b + e) := mul_le_mul_of_nonneg_left hsum henonneg
    _ = ‖residualTaylorError data x z‖ *
        (2 * ‖fderiv ℝ data.forward x (z - x)‖ + ‖residualTaylorError data x z‖) := by
          rfl

/-- On a certified Taylor window, the Gaussian energy error is controlled by
the promoted quadratic remainder coefficient.  This is still pre-exponential:
turning it into a uniform likelihood ratio requires the A4 normal rescaling
and the shared `G_q` domination, which remain separate obligations. -/
theorem abs_sq_norm_residual_sub_sq_norm_linear_le_certifiedTaylor_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    {z : NSRSAmbient d} (hz : z ∈ Metric.ball x r) :
    |‖data.residual z‖ ^ 2 - ‖fderiv ℝ data.forward x (z - x)‖ ^ 2| ≤
      (K * ‖z - x‖ ^ 2) *
        (2 * ‖fderiv ℝ data.forward x (z - x)‖ + K * ‖z - x‖ ^ 2) := by
  let b : ℝ := ‖fderiv ℝ data.forward x (z - x)‖
  let e : ℝ := ‖residualTaylorError data x z‖
  let E : ℝ := K * ‖z - x‖ ^ 2
  have heE : e ≤ E := by
    simpa only [e, E] using
      hTaylor.2.2.2 z hz
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hE : 0 ≤ E := he.trans heE
  have hbase := abs_sq_norm_residual_sub_sq_norm_linear_le_taylorError_of_mem_stratum
    data alpha hx z
  change |‖data.residual z‖ ^ 2 - b ^ 2| ≤ E * (2 * b + E)
  calc
    |‖data.residual z‖ ^ 2 - b ^ 2| ≤ e * (2 * b + e) := by
      simpa only [b, e] using hbase
    _ ≤ E * (2 * b + e) := by
      apply mul_le_mul_of_nonneg_right heE
      positivity
    _ ≤ E * (2 * b + E) := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · exact hE

end

end VPSP.P2NSRSResidualCoordinateComparison

#print axioms VPSP.P2NSRSResidualCoordinateComparison.residual_eq_linear_add_taylorError_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_norm_residual_sub_norm_linear_le_certifiedTaylor_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_sq_norm_residual_sub_sq_norm_linear_le_taylorError_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_sq_norm_residual_sub_sq_norm_linear_le_certifiedTaylor_of_mem_stratum
