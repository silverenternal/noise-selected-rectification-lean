import Research.NoiseSelectedRectification.RadialTwistMidpointCausticLinearization
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Research.NoiseSelectedRectification.RadialTwistMidpointOneCirclePrelimitTail
import Mathlib.Topology.Order.Compact

/-!
# Uniform midpoint gap on compact noncaustic source sets

For the actual radial twist, this file identifies the complete zero set of
the zero-noise midpoint interpolation: the origin together with the odd-phase
caustic circles.  Compact source sets avoiding that exact zero set therefore
have a strictly positive, attained output gap.

This gives the deterministic parent of a later exponentially small
noncaustic likelihood estimate.  It does not control the unbounded source
tail or assert uniformity while the compact set approaches a caustic circle.
-/

namespace VPSP.RadialTwistMidpointNoncausticCompactGap

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- Exact squared output radius of the complete zero-noise midpoint map. -/
theorem radiusSquared_midpointInterpolation
    (κ : ℝ) (x : ℝ × ℝ) :
    radiusSquared (midpointInterpolation κ x) =
      radiusSquared x *
        Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2 := by
  let θ : ℝ := affineProfile κ (radiusSquared x)
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hhalf := Real.cos_two_mul (θ / 2)
  have htwo : 2 * (θ / 2) = θ := by ring
  rw [htwo] at hhalf
  unfold midpointInterpolation affineRadialTwist radialTwist rotate
  change
    ((x.1 + (Real.cos (affineProfile κ (radiusSquared x)) * x.1 -
      Real.sin (affineProfile κ (radiusSquared x)) * x.2)) / 2) ^ 2 +
      ((x.2 + (Real.sin (affineProfile κ (radiusSquared x)) * x.1 +
        Real.cos (affineProfile κ (radiusSquared x)) * x.2)) / 2) ^ 2 =
      radiusSquared x *
        Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2
  dsimp [θ] at hcircle hhalf
  unfold radiusSquared at hcircle hhalf ⊢
  nlinarith

theorem radiusSquared_eq_zero_iff (x : ℝ × ℝ) :
    radiusSquared x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hx1 : x.1 = 0 := by
      unfold radiusSquared at h
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have hx2 : x.2 = 0 := by
      unfold radiusSquared at h
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    ext <;> simp_all
  · rintro rfl
    simp [radiusSquared]

/-- Away from the origin, vanishing midpoint output is equivalent to the
exact odd-phase caustic condition. -/
theorem midpointInterpolation_eq_zero_iff_of_ne_zero
    {κ : ℝ} {x : ℝ × ℝ} (hx : x ≠ 0) :
    midpointInterpolation κ x = 0 ↔
      radiusSquared x ∈ midpointCausticRadiusSqSet κ := by
  have hRpos : 0 < radiusSquared x := by
    have hRnonneg : 0 ≤ radiusSquared x := by
      unfold radiusSquared
      positivity
    have hRne : radiusSquared x ≠ 0 := by
      intro hzero
      exact hx ((radiusSquared_eq_zero_iff x).mp hzero)
    exact lt_of_le_of_ne hRnonneg (Ne.symm hRne)
  constructor
  · intro hzero
    have henergy :
        radiusSquared x *
          Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2 = 0 := by
      rw [← radiusSquared_midpointInterpolation]
      rw [hzero]
      simp [radiusSquared]
    have hcosSq :
        Real.cos (affineProfile κ (radiusSquared x) / 2) ^ 2 = 0 := by
      exact (mul_eq_zero.mp henergy).resolve_left (ne_of_gt hRpos)
    have hcos : Real.cos (affineProfile κ (radiusSquared x) / 2) = 0 :=
      sq_eq_zero_iff.mp hcosSq
    rcases Real.cos_eq_zero_iff.mp hcos with ⟨n, hn⟩
    refine ⟨hRpos.le, n, ?_⟩
    calc
      affineProfile κ (radiusSquared x) =
          2 * (affineProfile κ (radiusSquared x) / 2) := by ring
      _ = 2 * (((2 * (n : ℝ) + 1) * Real.pi) / 2) := by rw [hn]
      _ = Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
      _ = (n : ℝ) * (2 * Real.pi) + Real.pi := by ring
  · rintro ⟨_, n, hn⟩
    have hcos :
        Real.cos (affineProfile κ (radiusSquared x) / 2) = 0 := by
      rw [hn]
      apply Real.cos_eq_zero_iff.mpr
      refine ⟨n, ?_⟩
      ring
    have houtRadius : radiusSquared (midpointInterpolation κ x) = 0 := by
      rw [radiusSquared_midpointInterpolation, hcos]
      simp
    exact (radiusSquared_eq_zero_iff _).mp houtRadius

/-- Complete zero-set classification, including the origin separately from
the positive-radius caustic circles. -/
theorem midpointInterpolation_eq_zero_iff
    (κ : ℝ) (x : ℝ × ℝ) :
    midpointInterpolation κ x = 0 ↔
      x = 0 ∨ radiusSquared x ∈ midpointCausticRadiusSqSet κ := by
  by_cases hx : x = 0
  · subst x
    simp [midpointInterpolation, affineRadialTwist, radialTwist, rotate,
      radiusSquared]
  · rw [midpointInterpolation_eq_zero_iff_of_ne_zero hx]
    simp [hx]

theorem continuous_midpointInterpolation (κ : ℝ) :
    Continuous (midpointInterpolation κ) := by
  rw [show midpointInterpolation κ = fun x =>
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • affineRadialTwist κ x by
    funext x
    ext <;> simp [midpointInterpolation, smul_eq_mul] <;> ring]
  exact (continuous_id.const_smul (1 / 2 : ℝ)).add
    ((continuous_affineRadialTwist κ).const_smul (1 / 2 : ℝ))

/-- On every nonempty compact source set that avoids the classified zero set,
the actual midpoint output norm has an attained strictly positive lower bound.
This is the compact noncaustic gap required before estimating the likelihood
complement of the caustic tubes. -/
theorem exists_pos_le_norm_midpointInterpolation_on_compact
    {κ : ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (havoid : ∀ x ∈ K,
      x ≠ 0 ∧ radiusSquared x ∉ midpointCausticRadiusSqSet κ) :
    ∃ m > 0, ∀ x ∈ K, m ≤ ‖midpointInterpolation κ x‖ := by
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne
    ((continuous_midpointInterpolation κ).norm.continuousOn)
  let m := ‖midpointInterpolation κ x0‖
  have hm : 0 < m := by
    have hne : midpointInterpolation κ x0 ≠ 0 := by
      intro hzero
      rcases (midpointInterpolation_eq_zero_iff κ x0).mp hzero with
        hxzero | hcaustic
      · exact (havoid x0 hx0).1 hxzero
      · exact (havoid x0 hx0).2 hcaustic
    exact norm_pos_iff.mpr hne
  refine ⟨m, hm, ?_⟩
  intro x hx
  exact hmin hx

/-- The zero-noise compact gap survives the actual OU-contracted midpoint at
small positive refresh.  The admissible scale is explicit: if `B` bounds the
source norm and `ε² B ≤ m`, the positive-refresh centre retains at least half
the zero-noise gap. -/
theorem half_gap_le_norm_ouContractedInterpolation_midpoint
    {κ ε m B : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {x : ℝ × ℝ} (hxB : ‖x‖ ≤ B)
    (hgap : m ≤ ‖midpointInterpolation κ x‖)
    (hscale : ε ^ 2 * B ≤ m) :
    m / 2 ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖ := by
  let G := ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x
  let F := midpointInterpolation κ x
  have hdiff : G - F =
      ((1 - (1 / 2 : ℝ)) * (ouRetainedScale (ε ^ 2) - 1)) • x := by
    dsimp [G, F]
    rw [midpointInterpolation_eq_straightInterpolation]
    exact ouContractedInterpolation_sub_straightInterpolation
      κ (ε ^ 2) (1 / 2 : ℝ) x
  have hsqrt := abs_sqrt_one_sub_sq_sub_one_le_sq hε
  have hdiffnorm : ‖G - F‖ ≤ ε ^ 2 * B / 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul]
    have hhalf : |1 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf]
    calc
      (1 / 2 : ℝ) * |ouRetainedScale (ε ^ 2) - 1| * ‖x‖
          ≤ (1 / 2 : ℝ) * (ε ^ 2) * B := by
            unfold ouRetainedScale
            gcongr
      _ = ε ^ 2 * B / 2 := by ring
  have htriangle : ‖F‖ ≤ ‖G‖ + ‖G - F‖ := by
    calc
      ‖F‖ = ‖G - (G - F)‖ := by congr 1; abel
      _ ≤ ‖G‖ + ‖G - F‖ := norm_sub_le _ _
  linarith

/-- Midpoint centre divided by the physical refresh scale. -/
def rescaledContractedMidpointCentre
    (κ ε : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ε⁻¹ • ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x

/-- Kernel height after the two-dimensional `ε²` cancellation. -/
def rescaledContractedMidpointKernel
    (κ ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  ε ^ 2 *
    additiveGaussianKernelReal
      (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
      (ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x) 0

theorem rescaledContractedMidpointKernel_eq
    {ε : ℝ} (hε : ε ≠ 0) (κ : ℝ) (x : ℝ × ℝ) :
    rescaledContractedMidpointKernel κ ε x =
      (2 / Real.pi) * Real.exp
        (-2 * radiusSquared (rescaledContractedMidpointCentre κ ε x)) := by
  have hrecover :
      ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x =
        ε • rescaledContractedMidpointCentre κ ε x := by
    simp [rescaledContractedMidpointCentre, hε]
  unfold rescaledContractedMidpointKernel additiveGaussianKernelReal
    ouPosteriorVariance
  rw [hrecover]
  have hradius : radiusSquared
      (0 - ε • rescaledContractedMidpointCentre κ ε x) =
      ε ^ 2 * radiusSquared (rescaledContractedMidpointCentre κ ε x) := by
    simp [radiusSquared, smul_eq_mul]
    ring_nf
  rw [hradius]
  field_simp [hε, Real.pi_ne_zero]
  ring_nf

/-- A retained compact noncaustic gap yields an explicit exponentially small
rescaled kernel.  This is a pointwise likelihood theorem for the actual
positive-refresh centre, not merely for the zero-noise map. -/
theorem rescaledContractedMidpointKernel_le_of_half_gap
    {κ ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m)
    {x : ℝ × ℝ}
    (hgap : m / 2 ≤
      ‖ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x‖) :
    rescaledContractedMidpointKernel κ ε x ≤
      (2 / Real.pi) * Real.exp (-(m ^ 2) / (2 * ε ^ 2)) := by
  let G := ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) x
  let Z := rescaledContractedMidpointCentre κ ε x
  have hhalf0 : 0 ≤ m / 2 := by positivity
  have hnormsq : (m / 2) ^ 2 ≤ ‖G‖ ^ 2 :=
    (sq_le_sq₀ hhalf0 (norm_nonneg G)).2 hgap
  have henergy : (m / 2) ^ 2 ≤ radiusSquared G :=
    hnormsq.trans (productNormSq_le_radiusSquared G)
  have hscaledEnergy : radiusSquared Z =
      (ε ^ 2)⁻¹ * radiusSquared G := by
    unfold Z rescaledContractedMidpointCentre
    simp [radiusSquared, smul_eq_mul]
    field_simp [ne_of_gt hε]
    ring
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hexponent :
      -2 * radiusSquared Z ≤ -(m ^ 2) / (2 * ε ^ 2) := by
    rw [hscaledEnergy]
    have hmul := mul_le_mul_of_nonneg_left henergy (show 0 ≤ (ε ^ 2)⁻¹ by positivity)
    have hneg := mul_le_mul_of_nonpos_left hmul (show (-2 : ℝ) ≤ 0 by norm_num)
    calc
      -2 * ((ε ^ 2)⁻¹ * radiusSquared G)
          ≤ -2 * ((ε ^ 2)⁻¹ * (m / 2) ^ 2) := hneg
      _ = -(m ^ 2) / (2 * ε ^ 2) := by
        field_simp [ne_of_gt hε]
  rw [rescaledContractedMidpointKernel_eq (ne_of_gt hε)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)

end

end VPSP.RadialTwistMidpointNoncausticCompactGap

#print axioms VPSP.RadialTwistMidpointNoncausticCompactGap.midpointInterpolation_eq_zero_iff
#print axioms VPSP.RadialTwistMidpointNoncausticCompactGap.exists_pos_le_norm_midpointInterpolation_on_compact
#print axioms VPSP.RadialTwistMidpointNoncausticCompactGap.half_gap_le_norm_ouContractedInterpolation_midpoint
#print axioms VPSP.RadialTwistMidpointNoncausticCompactGap.rescaledContractedMidpointKernel_le_of_half_gap
