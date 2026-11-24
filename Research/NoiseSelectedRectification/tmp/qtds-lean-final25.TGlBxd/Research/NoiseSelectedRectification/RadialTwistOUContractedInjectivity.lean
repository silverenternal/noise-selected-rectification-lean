import Research.NoiseSelectedRectification.RadialTwistOUContractedMap
import Research.NoiseSelectedRectification.RadialTwistCoreInjectivity

/-!
# Derivative and injectivity budget for the OU-contracted centre

For

`G_(c,t)(x) = (1-t) sqrt(1-c) x + t T_kappa(x)`,

the identity coefficient differs from the zero-noise interpolation.  This file
derives the actual Frechet derivative and proves core lower-Lipschitz bounds
from scratch.  The old `F_t` injectivity theorem is not reused as if the maps
were equal.

The sharp perturbative factor proved below is

`(1-t) sqrt(1-c) + t - 18 alpha t`.

It exposes the genuine boundary obstruction: at `c=1,t=0`, the centre is the
constant zero map and cannot be injective.
-/

namespace VPSP.RadialTwistOUContractedInjectivity

open Set
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- The actual Frechet derivative of the OU-contracted centre. -/
def ouContractedInterpolationDerivative (κ c t : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 - t) * ouRetainedScale c) • ContinuousLinearMap.id ℝ (ℝ × ℝ) +
    t • affineRadialTwistDerivative κ z

theorem hasFDerivAt_ouContractedInterpolation (κ c t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (ouContractedInterpolation κ c t)
      (ouContractedInterpolationDerivative κ c t z) z := by
  have hlinear : HasFDerivAt
      (fun w : ℝ × ℝ => ((1 - t) * ouRetainedScale c) • w)
      (((1 - t) * ouRetainedScale c) •
        ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasFDerivAt_id z).const_smul ((1 - t) * ouRetainedScale c)
  have htwist : HasFDerivAt
      (fun w : ℝ × ℝ => t • affineRadialTwist κ w)
      (t • affineRadialTwistDerivative κ z) z :=
    (hasFDerivAt_affineRadialTwist κ z).const_smul t
  have hsum := hlinear.add htwist
  unfold ouContractedInterpolation ouContractedInterpolationDerivative
  convert hsum using 1 <;> try rfl
  ext <;> simp [smul_eq_mul] <;> ring

/-- Matrix-free representation of the zero-noise derivative, used only to
compare the two genuinely different derivatives. -/
theorem straightInterpolationDerivative_eq_id_add_twist
    (κ t : ℝ) (z : ℝ × ℝ) :
    straightInterpolationDerivative κ t z =
      (1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        t • affineRadialTwistDerivative κ z := by
  unfold straightInterpolationDerivative affineRadialTwistDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [Matrix.toLin_finTwoProd_toContinuousLinearMap]

/-- Exact derivative perturbation relative to the zero-noise centre. -/
theorem ouDerivative_sub_straightDerivative
    (κ c t : ℝ) (z : ℝ × ℝ) :
    ouContractedInterpolationDerivative κ c t z -
        straightInterpolationDerivative κ t z =
      ((1 - t) * (ouRetainedScale c - 1)) •
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [straightInterpolationDerivative_eq_id_add_twist]
  unfold ouContractedInterpolationDerivative
  module

/-- Exact operator-norm size of the derivative perturbation. -/
theorem norm_ouDerivative_sub_straightDerivative
    (κ c t : ℝ) (z : ℝ × ℝ) :
    ‖ouContractedInterpolationDerivative κ c t z -
        straightInterpolationDerivative κ t z‖ =
      |(1 - t) * (ouRetainedScale c - 1)| := by
  rw [ouDerivative_sub_straightDerivative]
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- Physical OU scales lie in `[0,1]`. -/
theorem ouRetainedScale_mem_Icc {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    ouRetainedScale c ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Real.sqrt_nonneg _
  · unfold ouRetainedScale
    rw [Real.sqrt_le_one]
    linarith

/-- The retained-scale loss is bounded above by the physical noise level. -/
theorem one_sub_ouRetainedScale_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - ouRetainedScale c ≤ c := by
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hsq : ouRetainedScale c ^ 2 = 1 - c := by
    unfold ouRetainedScale
    rw [Real.sq_sqrt]
    linarith
  nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]

/-- In the physical range, the exact relative perturbation is nonnegative and
bounded by `(1-t)c`. -/
theorem norm_ouDerivative_sub_straightDerivative_le_noise
    {κ c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℝ × ℝ) :
    ‖ouContractedInterpolationDerivative κ c t z -
        straightInterpolationDerivative κ t z‖ ≤ (1 - t) * c := by
  rw [norm_ouDerivative_sub_straightDerivative]
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1),
    abs_of_nonpos (sub_nonpos.mpr hs.2)]
  have hgap : -(ouRetainedScale c - 1) ≤ c := by
    linarith [one_sub_ouRetainedScale_le hc0 hc1]
  exact mul_le_mul_of_nonneg_left hgap
    (sub_nonneg.mpr ht1)

/-- Exact algebraic decomposition used for the sharp core estimate. -/
theorem ouContractedInterpolation_sub_decomposition
    (κ c t : ℝ) (x y : ℝ × ℝ) :
    ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x =
      ((1 - t) * ouRetainedScale c + t) • (y - x) +
        t • (affineDisplacement κ y - affineDisplacement κ x) := by
  ext <;>
    simp [ouContractedInterpolation, affineDisplacement, smul_eq_mul] <;>
    ring

/-- Honest sharp lower-Lipschitz budget on the LC2 core.  Unlike the
zero-noise theorem, the retained-scale coefficient remains visible. -/
theorem ouContractedInterpolation_lower_lipschitz_on_core
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    ((1 - t) * ouRetainedScale c + t - 18 * α * t) * ‖y - x‖ ≤
      ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x‖ := by
  have hlip := affineDisplacement_lipschitz_on_core hκ hκsmall hx hy
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have ha : 0 ≤ (1 - t) * ouRetainedScale c + t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hs.1) ht0
  have hrearrange :
      ((1 - t) * ouRetainedScale c + t) • (y - x) =
        (ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x) -
          t • (affineDisplacement κ y - affineDisplacement κ x) := by
    rw [ouContractedInterpolation_sub_decomposition]
    abel
  have htri :
      ‖((1 - t) * ouRetainedScale c + t) • (y - x)‖ ≤
        ‖ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x‖ +
          ‖t • (affineDisplacement κ y - affineDisplacement κ x)‖ := by
    rw [hrearrange]
    exact norm_sub_le _ _
  have hscaled :
      ‖t • (affineDisplacement κ y - affineDisplacement κ x)‖ ≤
        t * (18 * α * ‖y - x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hlip ht0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at htri
  nlinarith

/-- Lower-Lipschitz estimate written explicitly as a perturbation of the
zero-noise `F_t` factor.  It is weaker than the sharp bound because it drops
the factor `t` from the nonlinear displacement budget, but it cleanly isolates
the OU contraction loss. -/
theorem ouContractedInterpolation_lower_lipschitz_via_straight
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    (1 - 18 * α - (1 - t) * (1 - ouRetainedScale c)) * ‖y - x‖ ≤
      ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x‖ := by
  have hsharp := ouContractedInterpolation_lower_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1 hx hy
  have hα0 : 0 ≤ α := by
    have := abs_pos.mpr hκ
    linarith [hκsmall]
  have hcoeff :
      1 - 18 * α - (1 - t) * (1 - ouRetainedScale c) ≤
        (1 - t) * ouRetainedScale c + t - 18 * α * t := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (y - x))).trans hsharp

/-- Fully explicit conservative lower bound using only the physical noise
level rather than its square root. -/
theorem ouContractedInterpolation_lower_lipschitz_noise_budget
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    (1 - 18 * α - (1 - t) * c) * ‖y - x‖ ≤
      ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x‖ := by
  have hrelative := ouContractedInterpolation_lower_lipschitz_via_straight
    hκ hκsmall hc0 hc1 ht0 ht1 hx hy
  have hgap := one_sub_ouRetainedScale_le hc0 hc1
  have hcoeff :
      1 - 18 * α - (1 - t) * c ≤
        1 - 18 * α - (1 - t) * (1 - ouRetainedScale c) := by
    have := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ht1)
    linarith
  exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (y - x))).trans hrelative

/-- A direct and exact sufficient budget for core injectivity. -/
theorem ouContractedInterpolation_injectiveOn_radialCore_of_budget
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbudget : 18 * α * t < (1 - t) * ouRetainedScale c + t) :
    Set.InjOn (ouContractedInterpolation κ c t) (radialCore κ α) := by
  intro x hx y hy heq
  have hlower := ouContractedInterpolation_lower_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1 hx hy
  rw [heq, sub_self, norm_zero] at hlower
  have hfactor : 0 < (1 - t) * ouRetainedScale c + t - 18 * α * t := by
    linarith
  have hnorm : ‖y - x‖ = 0 := by
    nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- Simpler sufficient budget obtained from the relative-`F_t` operator
perturbation.  It is conservative but explicit in the physical noise `c`. -/
theorem ouContractedInterpolation_injectiveOn_radialCore_of_noise_budget
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hbudget : 18 * α + (1 - t) * c < 1) :
    Set.InjOn (ouContractedInterpolation κ c t) (radialCore κ α) := by
  apply ouContractedInterpolation_injectiveOn_radialCore_of_budget
    hκ hκsmall hc0 hc1 ht0 ht1
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hgap := one_sub_ouRetainedScale_le hc0 hc1
  have hα0 : 0 ≤ α := by
    have := abs_pos.mpr hκ
    linarith [hκsmall]
  have h18 : 18 * α * t ≤ 18 * α := by
    nlinarith
  have hscale : (1 - t) * (1 - ouRetainedScale c) ≤ (1 - t) * c :=
    mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ht1)
  have hid : (1 - t) * ouRetainedScale c + t =
      1 - (1 - t) * (1 - ouRetainedScale c) := by ring
  rw [hid]
  linarith

/-- For every strict physical noise level `c<1`, the original `alpha<1/18`
threshold still guarantees injectivity for each `t in [0,1]`, but its lower
Lipschitz constant is not uniform as `c -> 1` and `t -> 0`. -/
theorem ouContractedInterpolation_injectiveOn_radialCore_of_noise_lt_one
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Set.InjOn (ouContractedInterpolation κ c t) (radialCore κ α) := by
  apply ouContractedInterpolation_injectiveOn_radialCore_of_budget
    hκ hκsmall hc0 hc1.le ht0 ht1
  have hspos : 0 < ouRetainedScale c := by
    unfold ouRetainedScale
    exact Real.sqrt_pos.2 (sub_pos.mpr hc1)
  have hfactor : 0 < 1 - 18 * α := by nlinarith
  by_cases ht : t = 1
  · subst t
    simpa using hfactor
  · have htlt : t < 1 := lt_of_le_of_ne ht1 ht
    have hleft : 0 < (1 - t) * ouRetainedScale c :=
      mul_pos (sub_pos.mpr htlt) hspos
    have hright : 0 ≤ t * (1 - 18 * α) := mul_nonneg ht0 hfactor.le
    have : 0 < (1 - t) * ouRetainedScale c + t * (1 - 18 * α) :=
      add_pos_of_pos_of_nonneg hleft hright
    nlinarith

/-- At the fully refreshed boundary `c=1`, every strictly positive
interpolation time remains injective on the core under `alpha<1/18`; only the
zero-time slice is lost. -/
theorem ouContractedInterpolation_c_one_injectiveOn_radialCore_of_t_pos
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Set.InjOn (ouContractedInterpolation κ 1 t) (radialCore κ α) := by
  apply ouContractedInterpolation_injectiveOn_radialCore_of_budget
    hκ hκsmall (by norm_num) (by norm_num) ht0.le ht1
  simp [ouRetainedScale]
  have hfactor : 0 < 1 - 18 * α := by nlinarith
  nlinarith

/-- Boundary counterexample: full source refresh and zero interpolation time
destroy all source information, independently of `kappa`. -/
theorem ouContractedInterpolation_c_one_t_zero_not_injective (κ : ℝ) :
    ¬Function.Injective (ouContractedInterpolation κ 1 0) := by
  intro hinj
  have heq : ouContractedInterpolation κ 1 0 (0, 0) =
      ouContractedInterpolation κ 1 0 (1, 0) := by
    simp [ouContractedInterpolation, ouRetainedScale]
  have := hinj heq
  norm_num at this

end

end VPSP.RadialTwistOUContractedInjectivity

#print axioms VPSP.RadialTwistOUContractedInjectivity.hasFDerivAt_ouContractedInterpolation
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouDerivative_sub_straightDerivative
#print axioms VPSP.RadialTwistOUContractedInjectivity.norm_ouDerivative_sub_straightDerivative
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_lower_lipschitz_on_core
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_lower_lipschitz_via_straight
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_lower_lipschitz_noise_budget
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_injectiveOn_radialCore_of_budget
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_injectiveOn_radialCore_of_noise_lt_one
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_c_one_injectiveOn_radialCore_of_t_pos
#print axioms VPSP.RadialTwistOUContractedInjectivity.ouContractedInterpolation_c_one_t_zero_not_injective
