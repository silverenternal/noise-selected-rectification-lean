import Research.NoiseSelectedRectification.RadialTwistMidpointCausticLinearization
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quadratic radial remainder at a midpoint caustic

The first-order caustic linearization is upgraded here along an actual radial
slice of the complete midpoint interpolation.  The proof first isolates a
reusable one-dimensional calculus atom: a function whose displayed derivative
is `C¹` has a locally uniform quadratic Taylor remainder.  It is then applied
to the concrete axis slice `s ↦ midpointInterpolation κ (s, 0)`.

The target carries the product max norm.  Thus the final norm estimate controls
both output coordinates, not only the oriented scalar trace.  This remains a
one-dimensional normal-slice statement; it is not a uniform tubular estimate
and does not imply a denominator asymptotic by itself.
-/

namespace VPSP.RadialTwistMidpointCausticRadialRemainder

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization

noncomputable section

/-- A `C¹` displayed derivative gives a genuine local quadratic remainder.
This vector-valued form is useful because `ℝ × ℝ` carries the product max norm
in the radial-twist development. -/
theorem exists_local_quadratic_remainder_of_contDiff_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (x : ℝ)
    (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ContDiff ℝ 1 f') :
    ∃ C > 0, ∃ ρ > 0, ∀ h : ℝ, |h| ≤ ρ →
      ‖f (x + h) - f x - h • f' x‖ ≤ C * |h| ^ 2 := by
  obtain ⟨K, t, ht, hLip⟩ := hf'.contDiffAt.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨(K : ℝ) + 1, by positivity, ε / 2, by positivity, ?_⟩
  intro h hh
  have hhalf_lt : ε / 2 < ε := by linarith
  have hdist_end : dist (x + h) x < ε := by
    rw [Real.dist_eq]
    simpa [abs_sub_comm] using hh.trans_lt hhalf_lt
  have hx_t : x ∈ t := by
    apply hball
    exact Metric.mem_ball_self hε
  have hend_t : x + h ∈ t := hball (by simpa [dist_comm] using hdist_end)
  let q : ℝ → E := f - fun y => y • f' x
  have hq : ∀ y, HasDerivAt q (f' y - f' x) y := by
    intro y
    simpa only [q, id_eq, one_smul] using
      (hf y).sub ((hasDerivAt_id y).smul_const (f' x))
  have hsegment_t : uIcc x (x + h) ⊆ t := by
    intro y hy
    apply hball
    have hydist : dist x y ≤ dist x (x + h) := Real.dist_left_le_of_mem_uIcc hy
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (by simpa [dist_comm] using hydist)
      (by simpa [dist_comm] using hdist_end)
  have hbound : ∀ y ∈ uIcc x (x + h), ‖f' y - f' x‖ ≤ ((K : ℝ) + 1) * |h| := by
    intro y hy
    have hy_t : y ∈ t := hsegment_t hy
    have hlip := hLip.norm_sub_le hy_t hx_t
    have hydist : dist y x ≤ dist (x + h) x := by
      simpa [dist_comm] using Real.dist_left_le_of_mem_uIcc hy
    calc
      ‖f' y - f' x‖ ≤ (K : ℝ) * dist y x := hlip
      _ ≤ (K : ℝ) * dist (x + h) x := by
        gcongr
      _ = (K : ℝ) * |h| := by simp
      _ ≤ ((K : ℝ) + 1) * |h| := by
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hq y).hasDerivWithinAt) hbound (convex_uIcc x (x + h))
    (left_mem_uIcc : x ∈ uIcc x (x + h))
    (right_mem_uIcc : x + h ∈ uIcc x (x + h))
  change ‖f (x + h) - f x - h • f' x‖ ≤ ((K : ℝ) + 1) * |h| ^ 2
  calc
    ‖f (x + h) - f x - h • f' x‖ = ‖q (x + h) - q x‖ := by
      congr 1
      simp only [q, Pi.sub_apply]
      module
    _ ≤ (((K : ℝ) + 1) * |h|) * ‖(x + h) - x‖ := hmv
    _ = ((K : ℝ) + 1) * |h| ^ 2 := by
      simp [Real.norm_eq_abs, pow_two, mul_assoc]

section AxisRadialSlice

attribute [local instance 2000] SeminormedAddCommGroup.toAddCommGroup
attribute [local instance 3000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] NormedSpace.toModule

local instance radialRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

/-- The complete midpoint interpolation restricted to the horizontal radial
axis. -/
def midpointAxisMap (κ : ℝ) (s : ℝ) : ℝ × ℝ :=
  midpointInterpolation κ (s, 0)

/-- Exact derivative of the horizontal radial slice, before imposing the
caustic equation. -/
def midpointAxisDerivative (κ : ℝ) (s : ℝ) : ℝ × ℝ :=
  (((1 + Real.cos (affineProfile κ (s ^ 2))) / 2 -
      κ * s ^ 2 * Real.sin (affineProfile κ (s ^ 2))),
    (Real.sin (affineProfile κ (s ^ 2)) / 2 +
      κ * s ^ 2 * Real.cos (affineProfile κ (s ^ 2))))

theorem hasDerivAt_midpointAxisMap (κ s : ℝ) :
    HasDerivAt (midpointAxisMap κ) (midpointAxisDerivative κ s) s := by
  have hzero : HasDerivAt (fun _y : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  have hline : HasDerivAt (fun y : ℝ => (y, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk hzero
  have hcomp :=
    (hasFDerivAt_straightInterpolation κ (1 / 2 : ℝ) (s, 0)).comp_hasDerivAt s hline
  rw [← midpointInterpolation_eq_straightInterpolation] at hcomp
  have heq :
      straightInterpolationDerivative κ (1 / 2 : ℝ) (s, 0) (1, 0) =
        midpointAxisDerivative κ s := by
    ext <;>
      simp [straightInterpolationDerivative, midpointAxisDerivative,
        Matrix.toLin_finTwoProd_toContinuousLinearMap, radiusSquared] <;>
      ring
  change HasDerivAt (midpointInterpolation κ ∘ fun y : ℝ => (y, 0))
    (midpointAxisDerivative κ s) s
  rw [← heq]
  exact hcomp

theorem contDiff_one_midpointAxisDerivative (κ : ℝ) :
    ContDiff ℝ 1 (midpointAxisDerivative κ) := by
  unfold midpointAxisDerivative affineProfile
  fun_prop

/-- On the radial axis, the square of the ambient product max norm agrees
exactly with the Euclidean energy used by the radial-twist phase. -/
theorem axis_product_norm_sq_eq_radiusSquared (h : ℝ) :
    ‖(h, (0 : ℝ))‖ ^ 2 = radiusSquared (h, 0) := by
  simp [Prod.norm_def, Real.norm_eq_abs, radiusSquared, pow_two]

/-- At an odd-`π` caustic axis point, the axis derivative agrees exactly with
the coordinate-free caustic linearization applied to the unit radial vector. -/
theorem midpointAxisDerivative_eq_causticLinearization_unitRadial
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    midpointAxisDerivative κ r = causticLinearization κ (r, 0) (1, 0) := by
  rcases hradius.2 with ⟨n, hn⟩
  have hsin : Real.sin (affineProfile κ (r ^ 2)) = 0 := by
    rw [hn, add_comm, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pi
  have hcos : Real.cos (affineProfile κ (r ^ 2)) = -1 := by
    rw [hn]
    exact Real.cos_int_mul_two_pi_add_pi n
  apply Prod.ext
  · simp [midpointAxisDerivative, causticLinearization_apply, dot, quarterTurn,
      hsin, hcos]
  · simp [midpointAxisDerivative, causticLinearization_apply, dot, quarterTurn,
      hsin, hcos]
    ring

/-- Genuine quadratic normal-slice remainder for the actual midpoint map at
every axis representative of an odd-`π` caustic circle.  The constants may
depend on the fixed caustic point and twist strength. -/
theorem exists_midpointAxisMap_caustic_quadratic_remainder
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ C > 0, ∃ ρ > 0, ∀ h : ℝ, |h| ≤ ρ →
      ‖midpointInterpolation κ (r + h, 0) - midpointInterpolation κ (r, 0) -
          causticLinearization κ (r, 0) (h, 0)‖ ≤ C * |h| ^ 2 := by
  obtain ⟨C, hC, ρ, hρ, hrem⟩ :=
    exists_local_quadratic_remainder_of_contDiff_derivative
      (midpointAxisMap κ) (midpointAxisDerivative κ) r
      (hasDerivAt_midpointAxisMap κ) (contDiff_one_midpointAxisDerivative κ)
  refine ⟨C, hC, ρ, hρ, ?_⟩
  intro h hh
  have hlinear :
      h • midpointAxisDerivative κ r = causticLinearization κ (r, 0) (h, 0) := by
    rw [midpointAxisDerivative_eq_causticLinearization_unitRadial hradius]
    rw [← map_smul]
    congr 1
    ext <;> simp
  simpa only [midpointAxisMap, hlinear] using hrem h hh

/-- Equivalent energy-form remainder after using the true caustic collapse.
This is the form naturally consumed by a later Gaussian normal-coordinate
argument. -/
theorem exists_midpointAxisMap_caustic_quadratic_energy_remainder
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ C > 0, ∃ ρ > 0, ∀ h : ℝ, |h| ≤ ρ →
      ‖midpointInterpolation κ (r + h, 0) -
          causticLinearization κ (r, 0) (h, 0)‖ ≤
        C * radiusSquared (h, 0) := by
  obtain ⟨C, hC, ρ, hρ, hrem⟩ :=
    exists_midpointAxisMap_caustic_quadratic_remainder hradius
  refine ⟨C, hC, ρ, hρ, ?_⟩
  intro h hh
  have hcollapse : midpointInterpolation κ (r, 0) = 0 := by
    apply midpointInterpolation_eq_zero_of_radiusSq_mem hradius (r, 0)
    simp [radiusSquared]
  have hbound := hrem h hh
  rw [hcollapse, sub_zero] at hbound
  simpa [radiusSquared, pow_two] using hbound

end AxisRadialSlice

end

end VPSP.RadialTwistMidpointCausticRadialRemainder

#print axioms VPSP.RadialTwistMidpointCausticRadialRemainder.exists_local_quadratic_remainder_of_contDiff_derivative
#print axioms VPSP.RadialTwistMidpointCausticRadialRemainder.hasDerivAt_midpointAxisMap
#print axioms VPSP.RadialTwistMidpointCausticRadialRemainder.exists_midpointAxisMap_caustic_quadratic_remainder
#print axioms VPSP.RadialTwistMidpointCausticRadialRemainder.exists_midpointAxisMap_caustic_quadratic_energy_remainder
