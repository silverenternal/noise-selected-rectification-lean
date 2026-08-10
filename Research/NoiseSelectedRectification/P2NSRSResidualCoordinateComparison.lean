import Research.NoiseSelectedRectification.P2NSRSDerivedLocalGeometry
import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility
import Research.NoiseSelectedRectification.P1QuadraticNormalEnvelope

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

open Filter
open scoped Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSDerivedNormalScale
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1QuadraticNormalEnvelope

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

/-- An additive energy error yields a two-sided Gaussian-kernel comparison at
positive noise.  This elementary lemma is kept parameter-free so the later
normal-coordinate route can apply it to the literal residual energy without
changing the posterior definition. -/
theorem gaussianKernel_squeeze_of_abs_sub_le
    {a b e epsilon : ℝ} (hepsilon : 0 < epsilon)
    (herror : |a - b| ≤ e) :
    Real.exp (-(e / (2 * epsilon ^ 2))) * Real.exp (-(b / (2 * epsilon ^ 2))) ≤
      Real.exp (-(a / (2 * epsilon ^ 2))) ∧
    Real.exp (-(a / (2 * epsilon ^ 2))) ≤
      Real.exp (e / (2 * epsilon ^ 2)) * Real.exp (-(b / (2 * epsilon ^ 2))) := by
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hupper_energy : a ≤ b + e := by
    have h := (sub_le_iff_le_add).mp (le_trans (le_abs_self (a - b)) herror)
    simpa [add_comm] using h
  have hlower_energy : b - e ≤ a := by
    have h := (neg_le_of_abs_le herror)
    linarith
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquot : -(e + b) / (2 * epsilon ^ 2) ≤ -a / (2 * epsilon ^ 2) :=
      (div_le_div_iff_of_pos_right hden).2 (by linarith)
    convert hquot using 1 <;> ring
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquot : -a / (2 * epsilon ^ 2) ≤ (e - b) / (2 * epsilon ^ 2) :=
      (div_le_div_iff_of_pos_right hden).2 (by linarith)
    convert hquot using 1 <;> ring

/-- The literal certified Taylor error consequently controls the ratio between
the true residual Gaussian kernel and its derivative-linearised counterpart.
This is an exact pointwise A4 input; uniform integrability after normal
rescaling is still a separate `G_q`-domination obligation. -/
theorem residualGaussianKernel_squeeze_of_certifiedTaylor_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K epsilon : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hepsilon : 0 < epsilon) {z : NSRSAmbient d} (hz : z ∈ Metric.ball x r) :
    let E := (K * ‖z - x‖ ^ 2) *
      (2 * ‖fderiv ℝ data.forward x (z - x)‖ + K * ‖z - x‖ ^ 2)
    Real.exp (-(E / (2 * epsilon ^ 2))) *
        Real.exp (-(‖fderiv ℝ data.forward x (z - x)‖ ^ 2 / (2 * epsilon ^ 2))) ≤
      Real.exp (-(‖data.residual z‖ ^ 2 / (2 * epsilon ^ 2))) ∧
    Real.exp (-(‖data.residual z‖ ^ 2 / (2 * epsilon ^ 2))) ≤
      Real.exp (E / (2 * epsilon ^ 2)) *
        Real.exp (-(‖fderiv ℝ data.forward x (z - x)‖ ^ 2 / (2 * epsilon ^ 2))) := by
  dsimp
  exact gaussianKernel_squeeze_of_abs_sub_le hepsilon
    (abs_sq_norm_residual_sub_sq_norm_linear_le_certifiedTaylor_of_mem_stratum
      data alpha hx hTaylor hz)

/-- Under the physical normal rescaling `u ↦ epsilon • u`, the true residual
energy differs from its derivative-normal energy by an explicit `O(epsilon)`
quantity on every fixed normal coordinate.  Unlike a formal Taylor slogan,
the right-hand side is obtained from the same certified residual remainder
that defines the promoted NSR-S geometry.  This is the local energy atom for
the future fixed-cell DCT argument; it deliberately makes no assertion about
one common noncompact normal tail. -/
theorem abs_rescaledResidualEnergy_sub_linearEnergy_le_certifiedTaylor_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K epsilon : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hepsilon : 0 < epsilon)
    (u : submersionNormalSpace data.forward x)
    (hu : epsilon * ‖u‖ < r) :
    |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2) -
        ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2| ≤
      (K * ‖u‖ ^ 2) *
        (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ +
          K * epsilon ^ 2 * ‖u‖ ^ 2 / 2) := by
  have hz : x + ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d) ∈
      Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d) - x = (epsilon • u : submersionNormalSpace data.forward x) := by
      abel
    rw [hdiff, Submodule.norm_coe, norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon]
    exact hu
  have hsource := abs_sq_norm_residual_sub_sq_norm_linear_le_certifiedTaylor_of_mem_stratum
    data alpha hx hTaylor hz
  have hdiff : x + ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d) - x =
      (epsilon • u : submersionNormalSpace data.forward x) := by
    abel
  have hscaled_norm : ‖(epsilon • u : submersionNormalSpace data.forward x)‖ =
      epsilon * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon]
  have hscaled_norm_ambient :
      ‖((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d)‖ =
        epsilon * ‖u‖ := by
    simpa only [Submodule.norm_coe] using hscaled_norm
  have hlinear_scaled :
      ‖fderiv ℝ data.forward x ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d)‖ = epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ := by
    rw [show ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d) =
        epsilon • (u : NSRSAmbient d) by rfl, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hepsilon]
  rw [hdiff, hscaled_norm_ambient, hlinear_scaled] at hsource
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hden).2 hsource
  have hlhs :
      |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2) -
          ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2| =
        |‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2 -
          (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) ^ 2| /
          (2 * epsilon ^ 2) := by
    calc
      |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2) -
          ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2| =
        |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2 -
          (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) ^ 2) /
          (2 * epsilon ^ 2)| := by
          congr 1
          field_simp [ne_of_gt hepsilon]
      _ = |‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2 -
          (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) ^ 2| /
          |2 * epsilon ^ 2| := abs_div _ _
      _ = |‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2 -
          (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) ^ 2| /
          (2 * epsilon ^ 2) := by rw [abs_of_pos hden]
  rw [hlhs]
  calc
    |‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2 -
        (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) ^ 2| /
        (2 * epsilon ^ 2) ≤
        ((K * (epsilon * ‖u‖) ^ 2) *
          (2 * (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖) +
            K * (epsilon * ‖u‖) ^ 2)) / (2 * epsilon ^ 2) := hdiv
    _ = (K * ‖u‖ ^ 2) *
        (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ +
          K * epsilon ^ 2 * ‖u‖ ^ 2 / 2) := by
      field_simp [ne_of_gt hepsilon]

/-- The preceding rescaled energy defect is uniformly `O(epsilon)` on every
fixed normal ball.  The coefficient is fully explicit: it uses only the
same Taylor coefficient, the ball radius, and the operator norm of the
literal derivative at the stratum base.  This closes the compact-head
uniformity step without pretending to control a noncompact normal tail. -/
theorem abs_rescaledResidualEnergy_sub_linearEnergy_le_linear_on_normalBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K epsilon M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) (hM : 0 ≤ M)
    (u : submersionNormalSpace data.forward x)
    (hu : ‖u‖ ≤ M) (hu_window : epsilon * ‖u‖ < r) :
    |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2) -
        ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2| ≤
      epsilon * ((K * M ^ 2) *
        (‖fderiv ℝ data.forward x‖ * M + K * M ^ 2 / 2)) := by
  have hbase := abs_rescaledResidualEnergy_sub_linearEnergy_le_certifiedTaylor_of_mem_stratum
    data alpha hx hTaylor hepsilon u hu_window
  have hK : 0 ≤ K := hTaylor.2.2.1
  have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg _
  have hu_sq : ‖u‖ ^ 2 ≤ M ^ 2 := by
    exact (sq_le_sq₀ hu_nonneg hM).mpr hu
  have hlinear : ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ≤
      ‖fderiv ℝ data.forward x‖ * ‖u‖ := by
    simpa only [Submodule.norm_coe] using (fderiv ℝ data.forward x).le_opNorm (u : NSRSAmbient d)
  have hlinear_M : ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ≤
      ‖fderiv ℝ data.forward x‖ * M := by
    calc
      ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ≤
          ‖fderiv ℝ data.forward x‖ * ‖u‖ := hlinear
      _ ≤ ‖fderiv ℝ data.forward x‖ * M :=
        mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have hepsilon_sq : epsilon ^ 2 ≤ epsilon := by
    nlinarith
  have hinner :
      epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ +
          K * epsilon ^ 2 * ‖u‖ ^ 2 / 2 ≤
        epsilon * (‖fderiv ℝ data.forward x‖ * M + K * M ^ 2 / 2) := by
    calc
      epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ +
          K * epsilon ^ 2 * ‖u‖ ^ 2 / 2 ≤
          epsilon * (‖fderiv ℝ data.forward x‖ * M) +
            K * epsilon ^ 2 * (M ^ 2) / 2 := by
              gcongr
      _ ≤ epsilon * (‖fderiv ℝ data.forward x‖ * M) +
            K * epsilon * (M ^ 2) / 2 := by
              gcongr
      _ = epsilon * (‖fderiv ℝ data.forward x‖ * M + K * M ^ 2 / 2) := by ring
  calc
    |(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2) -
        ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2| ≤
        (K * ‖u‖ ^ 2) *
          (epsilon * ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ +
            K * epsilon ^ 2 * ‖u‖ ^ 2 / 2) := hbase
    _ ≤ (K * M ^ 2) *
          (epsilon * (‖fderiv ℝ data.forward x‖ * M + K * M ^ 2 / 2)) := by
            gcongr
    _ = epsilon * ((K * M ^ 2) *
        (‖fderiv ℝ data.forward x‖ * M + K * M ^ 2 / 2)) := by ring

/-- On the F-derived normal window, the actual nonlinear residual retains half
of the derivative-derived normal scale.  This connects the literal NSR-S
residual to the existing quadratic-normal envelope without giving the caller
a scale or a reach: both are already the F-side Taylor certificate and the
rank-selected normal inverse.  The strict radius is intentional, because the
certificate is valid on an open ball. -/
theorem residualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K epsilon : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hepsilon : 0 < epsilon)
    (u : submersionNormalSpace data.forward x)
    (hu : ‖u‖ < NSRSFibreSkeleton.usableRadiusFrom r
      (derivedNormalLowerScale data x) K) :
    Real.exp (-(‖data.residual (x + (u : NSRSAmbient d))‖ ^ 2) /
        (2 * epsilon ^ 2)) ≤
      Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) /
        (2 * epsilon ^ 2)) := by
  let sigma := derivedNormalLowerScale data x
  have hsigma : 0 < sigma := derivedNormalLowerScale_pos data x
  have hK : 0 ≤ K := hTaylor.2.2.1
  have hu_scale : ‖u‖ ≤ sigma / (2 * (K + 1)) := by
    have hmin := (lt_min_iff.mp hu).2
    exact hmin.le
  have hu_radius : ‖u‖ < r := by
    exact (lt_min_iff.mp hu).1
  have hz : x + (u : NSRSAmbient d) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hu_radius
  apply gaussian_likelihood_le_of_linear_scale_and_quadratic_remainder
    (fun v : submersionNormalSpace data.forward x => data.residual (x + (v : NSRSAmbient d)))
    (fun v : submersionNormalSpace data.forward x => fderiv ℝ data.forward x (v : NSRSAmbient d))
    sigma K epsilon u hsigma hK hepsilon
  · calc
      sigma * ‖u‖ ≤ ‖rankSelectedNormalRestriction data.forward x u‖ :=
        derivedNormalLowerScale_mul_norm_le_rankSelectedNormalRestriction data x u
      _ = ‖submersionNormalRestriction data.forward x u‖ :=
        norm_rankSelectedNormalRestriction_apply data.forward x u
      _ = ‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ := rfl
  · rw [show data.residual (x + (u : NSRSAmbient d)) -
        fderiv ℝ data.forward x (u : NSRSAmbient d) =
        residualTaylorError data x (x + (u : NSRSAmbient d)) by
          rw [residual_eq_linear_add_taylorError_of_mem_stratum data alpha hx]
          abel]
    have hdiff : x + (u : NSRSAmbient d) - x = (u : NSRSAmbient d) := by abel
    simpa only [hdiff, Submodule.norm_coe] using
      hTaylor.2.2.2 (x + (u : NSRSAmbient d)) hz
  · exact hu_scale

/-- After the physical normal rescaling `u ↦ epsilon • u`, the preceding
literal likelihood envelope has a noise-independent Gaussian exponent.  The
radius condition is deliberately retained: this is a local DCT atom, not an
unjustified global normal-coordinate bound. -/
theorem rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K epsilon : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hepsilon : 0 < epsilon)
    (u : submersionNormalSpace data.forward x)
    (hu : epsilon * ‖u‖ < NSRSFibreSkeleton.usableRadiusFrom r
      (derivedNormalLowerScale data x) K) :
    Real.exp (-(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2)) ≤
      Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2) := by
  have hlocal := residualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    data alpha hx hTaylor hepsilon (epsilon • u) (by
      have hscaled_norm : ‖epsilon • u‖ = epsilon * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon]
      simpa only [hscaled_norm] using hu)
  have hscaled_norm : ‖epsilon • u‖ = epsilon * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hepsilon]
  have hepsilon_ne : epsilon ≠ 0 := ne_of_gt hepsilon
  have hexponent :
      -(((derivedNormalLowerScale data x / 2) * (epsilon * ‖u‖)) ^ 2) /
          (2 * epsilon ^ 2) =
        -(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2 := by
    field_simp [hepsilon_ne]
  rw [hscaled_norm, hexponent] at hlocal
  exact hlocal

/-- Every fixed rescaled normal coordinate eventually lies inside the literal
F-derived physical window.  This is the quantifier order needed for a later
pointwise dominated-convergence argument: the threshold may depend on the
normal coordinate, while the Gaussian majorant supplied by the preceding
theorem does not. -/
theorem exists_eventually_rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (u : submersionNormalSpace data.forward x) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ ⦃epsilon : ℝ⦄,
      0 < epsilon → epsilon < epsilon₀ →
        Real.exp (-(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
          NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2)) ≤
          Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2) := by
  let R := NSRSFibreSkeleton.usableRadiusFrom r (derivedNormalLowerScale data x) K
  have hR : 0 < R := by
    exact NSRSFibreSkeleton.usableRadiusFrom_pos hTaylor.1
      (derivedNormalLowerScale_pos data x) hTaylor.2.2.1
  let epsilon₀ := R / (‖u‖ + 1)
  have hden : 0 < ‖u‖ + 1 := by positivity
  have hepsilon₀ : 0 < epsilon₀ := div_pos hR hden
  refine ⟨epsilon₀, hepsilon₀, ?_⟩
  intro epsilon hepsilon hsmall
  apply rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    data alpha hx hTaylor hepsilon u
  have hfirst : epsilon * ‖u‖ ≤ epsilon * (‖u‖ + 1) := by
    apply mul_le_mul_of_nonneg_left _ hepsilon.le
    linarith [norm_nonneg u]
  have hsecond : epsilon * (‖u‖ + 1) < epsilon₀ * (‖u‖ + 1) :=
    mul_lt_mul_of_pos_right hsmall hden
  have hcancel : epsilon₀ * (‖u‖ + 1) = R := by
    dsimp [epsilon₀]
    field_simp [ne_of_gt hden]
  rw [hcancel] at hsecond
  exact hfirst.trans_lt hsecond

/-- On every bounded normal-coordinate truncation, one F-derived noise
threshold works uniformly.  This is stronger than the preceding pointwise
eventual statement, but still deliberately local in the normal variable; it
is the compact-head input for a later truncation-plus-tail argument rather
than a claimed global `G_q` majorant. -/
theorem exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K M : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (hM : 0 ≤ M) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ ⦃epsilon : ℝ⦄,
      0 < epsilon → epsilon < epsilon₀ → ∀ u : submersionNormalSpace data.forward x,
        ‖u‖ ≤ M →
          Real.exp (-(‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
            NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2)) ≤
            Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2) := by
  let R := NSRSFibreSkeleton.usableRadiusFrom r (derivedNormalLowerScale data x) K
  have hR : 0 < R := by
    exact NSRSFibreSkeleton.usableRadiusFrom_pos hTaylor.1
      (derivedNormalLowerScale_pos data x) hTaylor.2.2.1
  let epsilon₀ := R / (M + 1)
  have hden : 0 < M + 1 := by linarith
  have hepsilon₀ : 0 < epsilon₀ := div_pos hR hden
  refine ⟨epsilon₀, hepsilon₀, ?_⟩
  intro epsilon hepsilon hsmall u hu
  apply rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
    data alpha hx hTaylor hepsilon u
  have hfirst : epsilon * ‖u‖ ≤ epsilon * M :=
    mul_le_mul_of_nonneg_left hu hepsilon.le
  have hsecond : epsilon * M ≤ epsilon * (M + 1) := by
    apply mul_le_mul_of_nonneg_left _ hepsilon.le
    linarith
  have hthird : epsilon * (M + 1) < epsilon₀ * (M + 1) :=
    mul_lt_mul_of_pos_right hsmall hden
  have hcancel : epsilon₀ * (M + 1) = R := by
    dsimp [epsilon₀]
    field_simp [ne_of_gt hden]
  rw [hcancel] at hthird
  exact hfirst.trans_lt (hsecond.trans_lt hthird)

/-- For one literal stratum base and one fixed normal coordinate, the true
rescaled residual energy converges to the derivative-normal energy.  This is
the pointwise half of the local dominated-convergence argument: the Taylor
certificate supplies the rate, while the preceding normal-scale envelope
supplies domination.  The statement deliberately remains fixed-base and
fixed-normal-coordinate; neither a nonlinear area formula nor a noncompact
stratum summation is hidden here. -/
theorem tendsto_rescaledResidualEnergy_to_linearEnergy_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (u : submersionNormalSpace data.forward x) :
    Filter.Tendsto (fun epsilon : ℝ =>
      (‖data.residual (x + ((epsilon • u : submersionNormalSpace data.forward x) :
        NSRSAmbient d))‖ ^ 2) / (2 * epsilon ^ 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := (K * ‖u‖ ^ 2) *
    (‖fderiv ℝ data.forward x‖ * ‖u‖ + K * ‖u‖ ^ 2 / 2)
  have hrate : Filter.Tendsto (fun epsilon : ℝ => epsilon * C)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have hid : Filter.Tendsto (fun epsilon : ℝ => epsilon)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      change Filter.Tendsto id (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0)
      exact tendsto_id.mono_left (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0 from inf_le_left)
    have hconst : Filter.Tendsto (fun _epsilon : ℝ => C)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 C) := tendsto_const_nhds
    simpa using hid.mul hconst
  refine squeeze_zero' ?_ ?_ hrate
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · have hsmall_one : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), epsilon ∈ Set.Ioc 0 1 :=
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
    have hden : 0 < ‖u‖ + 1 := by positivity
    have hsmall_window : ∀ᶠ epsilon : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        epsilon ∈ Set.Ioc 0 (r / (‖u‖ + 1)) :=
      Ioc_mem_nhdsGT (div_pos hTaylor.1 hden)
    filter_upwards [hsmall_one, hsmall_window] with epsilon hepsilon_one hepsilon_window
    have hepsilon : 0 < epsilon := hepsilon_one.1
    have hu_lt : epsilon * ‖u‖ < r := by
      have hfirst : epsilon * ‖u‖ < epsilon * (‖u‖ + 1) := by
        apply mul_lt_mul_of_pos_left _ hepsilon
        linarith [norm_nonneg u]
      have hsecond : epsilon * (‖u‖ + 1) ≤
          (r / (‖u‖ + 1)) * (‖u‖ + 1) := by
        exact mul_le_mul_of_nonneg_right hepsilon_window.2 hden.le
      have hcancel : (r / (‖u‖ + 1)) * (‖u‖ + 1) = r := by
        field_simp [ne_of_gt hden]
      rw [hcancel] at hsecond
      exact hfirst.trans_le hsecond
    rw [Real.norm_eq_abs]
    simpa only [C] using
      abs_rescaledResidualEnergy_sub_linearEnergy_le_linear_on_normalBall
        data alpha hx hTaylor hepsilon hepsilon_one.2 (norm_nonneg _) u le_rfl hu_lt

/-- Exponentiating the preceding fixed-coordinate energy limit gives the
true nonlinear likelihood limit.  Together with
`rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum`, this
is precisely the pointwise-plus-local-majorant pair required by the standard
DCT step on a compact normal truncation. -/
theorem tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    {r K : ℝ} (hTaylor : IsCertifiedTaylorWindow data x r K)
    (u : submersionNormalSpace data.forward x) :
    Filter.Tendsto (fun epsilon : ℝ =>
      Real.exp (-((‖data.residual
        (x + ((epsilon • u : submersionNormalSpace data.forward x) : NSRSAmbient d))‖ ^ 2) /
          (2 * epsilon ^ 2))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (Real.exp (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2))) ) := by
  have henergy := tendsto_rescaledResidualEnergy_to_linearEnergy_of_mem_stratum
    data alpha hx hTaylor u
  exact Real.continuous_exp.continuousAt.tendsto.comp henergy.neg

end

end VPSP.P2NSRSResidualCoordinateComparison

#print axioms VPSP.P2NSRSResidualCoordinateComparison.residual_eq_linear_add_taylorError_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_norm_residual_sub_norm_linear_le_certifiedTaylor_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_sq_norm_residual_sub_sq_norm_linear_le_taylorError_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_sq_norm_residual_sub_sq_norm_linear_le_certifiedTaylor_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.gaussianKernel_squeeze_of_abs_sub_le
#print axioms VPSP.P2NSRSResidualCoordinateComparison.residualGaussianKernel_squeeze_of_certifiedTaylor_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_rescaledResidualEnergy_sub_linearEnergy_le_certifiedTaylor_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.abs_rescaledResidualEnergy_sub_linearEnergy_le_linear_on_normalBall
#print axioms VPSP.P2NSRSResidualCoordinateComparison.residualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.exists_eventually_rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall
#print axioms VPSP.P2NSRSResidualCoordinateComparison.tendsto_rescaledResidualEnergy_to_linearEnergy_of_mem_stratum
#print axioms VPSP.P2NSRSResidualCoordinateComparison.tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum
