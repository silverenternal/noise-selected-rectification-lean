import Research.NoiseSelectedRectification.RadialTwistOUContractedSurjectivity
import Research.NoiseSelectedRectification.RadialTwistPosteriorDenominatorSpatialModulus
import Research.NoiseSelectedRectification.PosteriorSeparationGate
import Research.NoiseSelectedRectification.TranslatedDilatedGaussianMass

/-!
# Target-dependent local denominator bound from an off-balance preimage

Off the contracted balance surface, vector surjectivity supplies a genuine
source point `x₀` with centre exactly equal to a prescribed observation `z`.
This file controls the nonlinear centre on a product-norm neighborhood of
that particular preimage.  The neighborhood radius, its Gaussian mass, and
the resulting posterior-denominator lower bound are all explicit and retain
their dependence on `radiusSquared x₀`, hence ultimately on `z`.

There is deliberately no compact-in-observation floor and no globally uniform
denominator claim.  The displayed lower bound degenerates as the bounded
preimage escapes into the Gaussian source tail.
-/

namespace VPSP.RadialTwistOUContractedLocalDenominator

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

theorem coordinate_abs_le_norm (x : ℝ × ℝ) :
    |x.1| ≤ ‖x‖ ∧ |x.2| ≤ ‖x‖ := by
  simp [Prod.norm_def, Real.norm_eq_abs]

/-- Uniform product-norm operator bound for planar rotation. -/
theorem norm_rotate_le_two_mul_norm (φ : ℝ) (x : ℝ × ℝ) :
    ‖rotate φ x‖ ≤ 2 * ‖x‖ := by
  have hx := coordinate_abs_le_norm x
  have hcos : |Real.cos φ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hsin : |Real.sin φ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩
  have hfirst :
      |Real.cos φ * x.1 - Real.sin φ * x.2| ≤ 2 * ‖x‖ := by
    calc
      |Real.cos φ * x.1 - Real.sin φ * x.2| ≤
          |Real.cos φ * x.1| + |Real.sin φ * x.2| := abs_sub _ _
      _ = |Real.cos φ| * |x.1| + |Real.sin φ| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hcos hx.1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hsin hx.2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖x‖ := by ring
  have hsecond :
      |Real.sin φ * x.1 + Real.cos φ * x.2| ≤ 2 * ‖x‖ := by
    calc
      |Real.sin φ * x.1 + Real.cos φ * x.2| ≤
          |Real.sin φ * x.1| + |Real.cos φ * x.2| := abs_add_le _ _
      _ = |Real.sin φ| * |x.1| + |Real.cos φ| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hsin hx.1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hcos hx.2 (abs_nonneg _) (by norm_num))
      _ = 2 * ‖x‖ := by ring
  simpa [rotate, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using
    And.intro hfirst hsecond

/-- A product norm is controlled by one plus the Euclidean energy. -/
theorem norm_le_one_add_radiusSquared (x : ℝ × ℝ) :
    ‖x‖ ≤ 1 + radiusSquared x := by
  have hsq := productNormSq_le_radiusSquared x
  have hn := norm_nonneg x
  by_cases hunit : ‖x‖ ≤ 1
  · have hr : 0 ≤ radiusSquared x := by
      unfold radiusSquared
      positivity
    linarith
  · have hone : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hunit)
    nlinarith

/-- Product-norm polarization bound for the Euclidean radial energy. -/
theorem abs_radiusSquared_sub_le_product
    (x y : ℝ × ℝ) :
    |radiusSquared y - radiusSquared x| ≤
      2 * (‖x‖ + ‖y‖) * ‖y - x‖ := by
  have hx := coordinate_abs_le_norm x
  have hy := coordinate_abs_le_norm y
  have hd := coordinate_abs_le_norm (y - x)
  have hsum1 : |y.1 + x.1| ≤ ‖y‖ + ‖x‖ := by
    calc
      |y.1 + x.1| ≤ |y.1| + |x.1| := abs_add_le _ _
      _ ≤ ‖y‖ + ‖x‖ := add_le_add hy.1 hx.1
  have hsum2 : |y.2 + x.2| ≤ ‖y‖ + ‖x‖ := by
    calc
      |y.2 + x.2| ≤ |y.2| + |x.2| := abs_add_le _ _
      _ ≤ ‖y‖ + ‖x‖ := add_le_add hy.2 hx.2
  have hdiff1 : |y.1 - x.1| ≤ ‖y - x‖ := by
    simpa using hd.1
  have hdiff2 : |y.2 - x.2| ≤ ‖y - x‖ := by
    simpa using hd.2
  unfold radiusSquared
  rw [show y.1 ^ 2 + y.2 ^ 2 - (x.1 ^ 2 + x.2 ^ 2) =
      (y.1 + x.1) * (y.1 - x.1) +
        (y.2 + x.2) * (y.2 - x.2) by ring]
  calc
    |(y.1 + x.1) * (y.1 - x.1) +
        (y.2 + x.2) * (y.2 - x.2)| ≤
      |(y.1 + x.1) * (y.1 - x.1)| +
        |(y.2 + x.2) * (y.2 - x.2)| := abs_add_le _ _
    _ = |y.1 + x.1| * |y.1 - x.1| +
        |y.2 + x.2| * |y.2 - x.2| := by rw [abs_mul, abs_mul]
    _ ≤ (‖y‖ + ‖x‖) * ‖y - x‖ +
        (‖y‖ + ‖x‖) * ‖y - x‖ := by gcongr
    _ = 2 * (‖x‖ + ‖y‖) * ‖y - x‖ := by ring

/-- Varying only the angle costs at most twice the angular displacement in
the ambient product norm. -/
theorem norm_rotate_sub_rotate_le
    (θ η : ℝ) (x : ℝ × ℝ) :
    ‖rotate θ x - rotate η x‖ ≤ 2 * |θ - η| * ‖x‖ := by
  have hx := coordinate_abs_le_norm x
  have hcos := Real.abs_cos_sub_cos_le θ η
  have hsin := Real.abs_sin_sub_sin_le θ η
  have hfirst :
      |(Real.cos θ - Real.cos η) * x.1 -
          (Real.sin θ - Real.sin η) * x.2| ≤
        2 * |θ - η| * ‖x‖ := by
    calc
      |(Real.cos θ - Real.cos η) * x.1 -
          (Real.sin θ - Real.sin η) * x.2| ≤
        |(Real.cos θ - Real.cos η) * x.1| +
          |(Real.sin θ - Real.sin η) * x.2| := abs_sub _ _
      _ = |Real.cos θ - Real.cos η| * |x.1| +
          |Real.sin θ - Real.sin η| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ |θ - η| * ‖x‖ + |θ - η| * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hcos hx.1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hsin hx.2 (abs_nonneg _) (abs_nonneg _))
      _ = 2 * |θ - η| * ‖x‖ := by ring
  have hsecond :
      |(Real.sin θ - Real.sin η) * x.1 +
          (Real.cos θ - Real.cos η) * x.2| ≤
        2 * |θ - η| * ‖x‖ := by
    calc
      |(Real.sin θ - Real.sin η) * x.1 +
          (Real.cos θ - Real.cos η) * x.2| ≤
        |(Real.sin θ - Real.sin η) * x.1| +
          |(Real.cos θ - Real.cos η) * x.2| := abs_add_le _ _
      _ = |Real.sin θ - Real.sin η| * |x.1| +
          |Real.cos θ - Real.cos η| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ |θ - η| * ‖x‖ + |θ - η| * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hsin hx.1 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul hcos hx.2 (abs_nonneg _) (abs_nonneg _))
      _ = 2 * |θ - η| * ‖x‖ := by ring
  simp only [rotate, Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub,
    max_le_iff]
  constructor
  · rw [show Real.cos θ * x.1 - Real.sin θ * x.2 -
        (Real.cos η * x.1 - Real.sin η * x.2) =
      (Real.cos θ - Real.cos η) * x.1 -
        (Real.sin θ - Real.sin η) * x.2 by ring]
    exact hfirst
  · rw [show Real.sin θ * x.1 + Real.cos θ * x.2 -
        (Real.sin η * x.1 + Real.cos η * x.2) =
      (Real.sin θ - Real.sin η) * x.1 +
        (Real.cos θ - Real.cos η) * x.2 by ring]
    exact hsecond

/-- Explicit local twist constant on the unit product ball about `x₀`. -/
def localTwistScale (κ : ℝ) (x0 : ℝ × ℝ) : ℝ :=
  2 + 12 * |κ| * (1 + radiusSquared x0)

/-- Explicit local contracted-centre constant.  The leading one makes the
scale uniformly positive, avoiding a hidden division-by-zero branch. -/
def contractedLocalScale (κ c t : ℝ) (x0 : ℝ × ℝ) : ℝ :=
  1 + |(1 - t) * ouRetainedScale c| + |t| * localTwistScale κ x0

theorem localTwistScale_nonneg (κ : ℝ) (x0 : ℝ × ℝ) :
    0 ≤ localTwistScale κ x0 := by
  unfold localTwistScale radiusSquared
  positivity

theorem contractedLocalScale_pos (κ c t : ℝ) (x0 : ℝ × ℝ) :
    0 < contractedLocalScale κ c t x0 := by
  unfold contractedLocalScale
  have htwist := localTwistScale_nonneg κ x0
  positivity

/-- Explicit local Lipschitz estimate for the nonlinear radial twist. -/
theorem affineRadialTwist_local_lipschitz
    {κ : ℝ} {x0 y : ℝ × ℝ} (hy : ‖y - x0‖ ≤ 1) :
    ‖affineRadialTwist κ y - affineRadialTwist κ x0‖ ≤
      localTwistScale κ x0 * ‖y - x0‖ := by
  let d := ‖y - x0‖
  let nx := ‖x0‖
  let ny := ‖y‖
  let R := radiusSquared x0
  let θy := affineProfile κ (radiusSquared y)
  let θx := affineProfile κ (radiusSquared x0)
  have hd : 0 ≤ d := norm_nonneg _
  have hR : 0 ≤ R := by
    dsimp [R]
    unfold radiusSquared
    positivity
  have hny : ny ≤ nx + 1 := by
    dsimp [ny, nx, d] at *
    calc
      ‖y‖ ≤ ‖x0‖ + ‖y - x0‖ := by
        have := norm_add_le x0 (y - x0)
        simpa [add_sub_cancel] using this
      _ ≤ ‖x0‖ + 1 := add_le_add (le_refl _) hy
  have hnx_sq : nx ^ 2 ≤ R := by
    simpa [nx, R] using productNormSq_le_radiusSquared x0
  have hnx : nx ≤ 1 + R := by
    simpa [nx, R] using norm_le_one_add_radiusSquared x0
  have hradial :
      |radiusSquared y - radiusSquared x0| ≤
        2 * (nx + ny) * d := by
    simpa [nx, ny, d, add_comm] using abs_radiusSquared_sub_le_product x0 y
  have hangle : |θy - θx| ≤ |κ| * (2 * (nx + ny) * d) := by
    dsimp [θy, θx, affineProfile]
    rw [show κ * (radiusSquared y - 4) - κ * (radiusSquared x0 - 4) =
      κ * (radiusSquared y - radiusSquared x0) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hradial (abs_nonneg κ)
  have hpoly : nx * (nx + ny) ≤ 3 * (1 + R) := by
    have hsum : nx + ny ≤ 2 * nx + 1 := by linarith
    have hmul : nx * (nx + ny) ≤ nx * (2 * nx + 1) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg x0)
    nlinarith
  have hrotation :
      ‖rotate θy x0 - rotate θx x0‖ ≤
        12 * |κ| * (1 + R) * d := by
    calc
      ‖rotate θy x0 - rotate θx x0‖ ≤ 2 * |θy - θx| * nx := by
        simpa [nx] using norm_rotate_sub_rotate_le θy θx x0
      _ ≤ 2 * (|κ| * (2 * (nx + ny) * d)) * nx := by gcongr
      _ = 4 * |κ| * (nx * (nx + ny)) * d := by ring
      _ ≤ 4 * |κ| * (3 * (1 + R)) * d := by gcongr
      _ = 12 * |κ| * (1 + R) * d := by ring
  have hrepr :
      affineRadialTwist κ y - affineRadialTwist κ x0 =
        rotate θy (y - x0) + (rotate θy x0 - rotate θx x0) := by
    dsimp [θy, θx]
    unfold affineRadialTwist radialTwist
    ext <;> simp [rotate] <;> ring
  rw [hrepr]
  calc
    ‖rotate θy (y - x0) + (rotate θy x0 - rotate θx x0)‖ ≤
        ‖rotate θy (y - x0)‖ + ‖rotate θy x0 - rotate θx x0‖ := norm_add_le _ _
    _ ≤ 2 * d + 12 * |κ| * (1 + R) * d :=
      add_le_add (by simpa [d] using norm_rotate_le_two_mul_norm θy (y - x0)) hrotation
    _ = localTwistScale κ x0 * ‖y - x0‖ := by
      simp only [localTwistScale, d, R]
      ring

/-- The full contracted centre inherits an explicit local Lipschitz bound. -/
theorem ouContractedInterpolation_local_lipschitz
    {κ c t : ℝ} {x0 y : ℝ × ℝ} (hy : ‖y - x0‖ ≤ 1) :
    ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0‖ ≤
      contractedLocalScale κ c t x0 * ‖y - x0‖ := by
  have htwist := affineRadialTwist_local_lipschitz (κ := κ) hy
  have hrepr :
      ouContractedInterpolation κ c t y - ouContractedInterpolation κ c t x0 =
        ((1 - t) * ouRetainedScale c) • (y - x0) +
          t • (affineRadialTwist κ y - affineRadialTwist κ x0) := by
    ext <;> simp [ouContractedInterpolation, smul_eq_mul] <;> ring
  rw [hrepr]
  calc
    ‖((1 - t) * ouRetainedScale c) • (y - x0) +
        t • (affineRadialTwist κ y - affineRadialTwist κ x0)‖ ≤
      ‖((1 - t) * ouRetainedScale c) • (y - x0)‖ +
        ‖t • (affineRadialTwist κ y - affineRadialTwist κ x0)‖ := norm_add_le _ _
    _ = |(1 - t) * ouRetainedScale c| * ‖y - x0‖ +
        |t| * ‖affineRadialTwist κ y - affineRadialTwist κ x0‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |(1 - t) * ouRetainedScale c| * ‖y - x0‖ +
        |t| * (localTwistScale κ x0 * ‖y - x0‖) := by gcongr
    _ ≤ contractedLocalScale κ c t x0 * ‖y - x0‖ := by
      unfold contractedLocalScale
      nlinarith [norm_nonneg (y - x0)]

/-- Positive source-neighborhood scale mapping into an output ball of radius
`eta`. -/
def sourceNeighborhoodScale (κ c t eta : ℝ) (x0 : ℝ × ℝ) : ℝ :=
  min 1 (eta / contractedLocalScale κ c t x0)

theorem sourceNeighborhoodScale_pos
    {κ c t eta : ℝ} {x0 : ℝ × ℝ} (heta : 0 < eta) :
    0 < sourceNeighborhoodScale κ c t eta x0 := by
  unfold sourceNeighborhoodScale
  exact lt_min (by norm_num)
    (div_pos heta (contractedLocalScale_pos κ c t x0))

/-- The selected source neighborhood maps into the fixed likelihood ball
around the exact centre `z`. -/
theorem localBox_maps_to_likelihood_ball
    {κ c t eta : ℝ} {x0 z y : ℝ × ℝ}
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation κ c t x0 = z)
    (hy : y ∈ localBox x0 (sourceNeighborhoodScale κ c t eta x0) 1) :
    ‖ouContractedInterpolation κ c t y - z‖ ≤ eta := by
  let δ := sourceNeighborhoodScale κ c t eta x0
  let L := contractedLocalScale κ c t x0
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδL : δ * L ≤ eta := by
    have hL : 0 < L := contractedLocalScale_pos κ c t x0
    have hδ : δ ≤ eta / L := min_le_right _ _
    calc
      δ * L ≤ (eta / L) * L := mul_le_mul_of_nonneg_right hδ hL.le
      _ = eta := by field_simp [ne_of_gt hL]
  have hyd : ‖y - x0‖ ≤ δ := by
    rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
    have hδ0 : 0 ≤ δ := by
      simpa [δ] using (sourceNeighborhoodScale_pos
        (κ := κ) (c := c) (t := t) (x0 := x0) heta).le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
      rw [abs_le] <;> constructor <;> dsimp [δ] at * <;> nlinarith
  rw [← hroot]
  have hlip := ouContractedInterpolation_local_lipschitz (κ := κ) (c := c) (t := t)
    (x0 := x0) (y := y) (hyd.trans hδ1)
  calc
    ‖ouContractedInterpolation κ c t y - ouContractedInterpolation κ c t x0‖ ≤
        L * ‖y - x0‖ := by simpa [L] using hlip
    _ ≤ L * δ := mul_le_mul_of_nonneg_left hyd (contractedLocalScale_pos κ c t x0).le
    _ = δ * L := mul_comm _ _
    _ ≤ eta := hδL

/-- Radius budget supplied by quantitative off-balance surjectivity. -/
def targetPreimageRadiusBudget (c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Real.sqrt (radiusSquared z) /
    |contractedIdentityCoefficient c t - t|) ^ 2

/-- A target-only local Lipschitz budget.  Its growth in the target radius is
visible rather than hidden behind compactness. -/
def targetLocalScale (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + |(1 - t) * ouRetainedScale c| +
    |t| * (2 + 12 * |κ| * (1 + targetPreimageRadiusBudget c t z))

def targetSourceNeighborhoodScale
    (κ c t eta : ℝ) (z : ℝ × ℝ) : ℝ :=
  min 1 (eta / targetLocalScale κ c t z)

theorem targetPreimageRadiusBudget_nonneg (c t : ℝ) (z : ℝ × ℝ) :
    0 ≤ targetPreimageRadiusBudget c t z := by
  unfold targetPreimageRadiusBudget
  positivity

theorem targetLocalScale_pos (κ c t : ℝ) (z : ℝ × ℝ) :
    0 < targetLocalScale κ c t z := by
  unfold targetLocalScale
  have hB := targetPreimageRadiusBudget_nonneg c t z
  positivity

theorem targetSourceNeighborhoodScale_pos
    {κ c t eta : ℝ} {z : ℝ × ℝ} (heta : 0 < eta) :
    0 < targetSourceNeighborhoodScale κ c t eta z := by
  unfold targetSourceNeighborhoodScale
  exact lt_min (by norm_num) (div_pos heta (targetLocalScale_pos κ c t z))

theorem contractedLocalScale_le_targetLocalScale
    {κ c t : ℝ} {x0 z : ℝ × ℝ}
    (hx0 : radiusSquared x0 ≤ targetPreimageRadiusBudget c t z) :
    contractedLocalScale κ c t x0 ≤ targetLocalScale κ c t z := by
  unfold contractedLocalScale localTwistScale targetLocalScale
  have hκ : 0 ≤ 12 * |κ| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hinner :
      2 + 12 * |κ| * (1 + radiusSquared x0) ≤
        2 + 12 * |κ| * (1 + targetPreimageRadiusBudget c t z) := by
    gcongr
  gcongr

/-- The target-only source scale works for every preimage satisfying the
quantitative surjectivity radius budget. -/
theorem targetLocalBox_maps_to_likelihood_ball
    {κ c t eta : ℝ} {x0 z y : ℝ × ℝ}
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation κ c t x0 = z)
    (hx0 : radiusSquared x0 ≤ targetPreimageRadiusBudget c t z)
    (hy : y ∈ localBox x0 (targetSourceNeighborhoodScale κ c t eta z) 1) :
    ‖ouContractedInterpolation κ c t y - z‖ ≤ eta := by
  let δ := targetSourceNeighborhoodScale κ c t eta z
  let Lx := contractedLocalScale κ c t x0
  let Lz := targetLocalScale κ c t z
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hLx : 0 ≤ Lx := (contractedLocalScale_pos κ c t x0).le
  have hLxz : Lx ≤ Lz := by
    simpa [Lx, Lz] using contractedLocalScale_le_targetLocalScale hx0
  have hδL : δ * Lz ≤ eta := by
    have hLz : 0 < Lz := targetLocalScale_pos κ c t z
    have hδ : δ ≤ eta / Lz := min_le_right _ _
    calc
      δ * Lz ≤ (eta / Lz) * Lz := mul_le_mul_of_nonneg_right hδ hLz.le
      _ = eta := by field_simp [ne_of_gt hLz]
  have hyd : ‖y - x0‖ ≤ δ := by
    rcases (mem_localBox_iff.mp hy) with ⟨h1l, h1u, h2l, h2u⟩
    have hδ0 : 0 ≤ δ := by
      simpa [δ] using (targetSourceNeighborhoodScale_pos
        (κ := κ) (c := c) (t := t) (z := z) heta).le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
      rw [abs_le] <;> constructor <;> dsimp [δ] at * <;> nlinarith
  rw [← hroot]
  have hlip := ouContractedInterpolation_local_lipschitz (κ := κ) (c := c) (t := t)
    (x0 := x0) (y := y) (hyd.trans hδ1)
  calc
    ‖ouContractedInterpolation κ c t y - ouContractedInterpolation κ c t x0‖ ≤
        Lx * ‖y - x0‖ := by simpa [Lx] using hlip
    _ ≤ Lx * δ := mul_le_mul_of_nonneg_left hyd hLx
    _ ≤ Lz * δ := mul_le_mul_of_nonneg_right hLxz
      (targetSourceNeighborhoodScale_pos (κ := κ) (c := c) (t := t) (z := z) heta).le
    _ = δ * Lz := mul_comm _ _
    _ ≤ eta := hδL

/-- Product-norm output control implies the Euclidean squared-separation
budget required by the Gaussian likelihood. -/
theorem radiusSquared_target_sub_center_le
    {κ c t eta : ℝ} {x0 z y : ℝ × ℝ}
    (heta : 0 < eta)
    (hroot : ouContractedInterpolation κ c t x0 = z)
    (hx0 : radiusSquared x0 ≤ targetPreimageRadiusBudget c t z)
    (hy : y ∈ localBox x0 (targetSourceNeighborhoodScale κ c t eta z) 1) :
    radiusSquared (z - ouContractedInterpolation κ c t y) ≤ 2 * eta ^ 2 := by
  have hnorm := targetLocalBox_maps_to_likelihood_ball heta hroot hx0 hy
  have henergy := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation κ c t y - z)
  have hsq : ‖ouContractedInterpolation κ c t y - z‖ ^ 2 ≤ eta ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) heta.le).2 hnorm
  have hrev : radiusSquared (z - ouContractedInterpolation κ c t y) =
      radiusSquared (ouContractedInterpolation κ c t y - z) := by
    unfold radiusSquared
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hrev]
  exact henergy.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

/-- The bounded preimage and its nontrivial source neighborhood are exposed
together; this is the witness used by the denominator proof below. -/
theorem exists_bounded_preimage_with_local_output_control
    {κ c t eta : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hgap : contractedIdentityCoefficient c t ≠ t)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    ∃ x0 : ℝ × ℝ,
      ouContractedInterpolation κ c t x0 = z ∧
      radiusSquared x0 ≤ targetPreimageRadiusBudget c t z ∧
      ∀ y ∈ localBox x0 (targetSourceNeighborhoodScale κ c t eta z) 1,
        ‖ouContractedInterpolation κ c t y - z‖ ≤ eta := by
  rcases exists_preimage_with_radius_bound hc ht hgap z with
    ⟨x0, hroot, hx0, _hx0norm⟩
  refine ⟨x0, hroot, ?_, ?_⟩
  · simpa [targetPreimageRadiusBudget] using hx0
  · intro y hy
    exact targetLocalBox_maps_to_likelihood_ball heta hroot
      (by simpa [targetPreimageRadiusBudget] using hx0) hy

/-- Any measurable source set with a pointwise kernel floor gives a lower
bound for the complete (not core-restricted) posterior denominator. -/
theorem local_mass_mul_kernelLower_le_posteriorDenominator
    {κ c t : ℝ} (z : ℝ × ℝ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (kernelLower : ENNReal)
    (hlower : ∀ x ∈ s,
      kernelLower ≤ posteriorAdditiveKernel c t
        (ouContractedInterpolation κ c t x) z) :
    kernelLower * standardGaussianMeasure s ≤ posteriorDenominator κ c t z := by
  have hk : Measurable (fun m : ℝ × ℝ => posteriorAdditiveKernel c t m z) := by
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  unfold posteriorDenominator
  rw [lintegral_map hk (measurable_ouContractedInterpolation κ c t)]
  calc
    kernelLower * standardGaussianMeasure s =
        ∫⁻ _x in s, kernelLower ∂standardGaussianMeasure :=
      (setLIntegral_const s kernelLower).symm
    _ ≤ ∫⁻ x in s,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure := setLIntegral_mono' hs hlower
    _ ≤ ∫⁻ x,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure := setLIntegral_le_lintegral _ _

/-- Fully explicit target-dependent ENNReal denominator lower bound.  Its
Gaussian density factor contains the target preimage radius budget and thus
decays as the observation moves outward. -/
def targetDependentDenominatorLower
    (κ c t eta : ℝ) (z : ℝ × ℝ) : ENNReal :=
  nearbyKernelLowerBound c t (2 * eta ^ 2) *
    (localGaussianDensityLower
      (targetPreimageRadiusBudget c t z)
      (targetSourceNeighborhoodScale κ c t eta z) 1 *
      ENNReal.ofReal
        (4 * targetSourceNeighborhoodScale κ c t eta z ^ 2))

theorem targetDependentDenominatorLower_le
    {κ c t eta : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hgap : contractedIdentityCoefficient c t ≠ t)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    targetDependentDenominatorLower κ c t eta z ≤
      posteriorDenominator κ c t z := by
  rcases exists_preimage_with_radius_bound hc ht hgap z with
    ⟨x0, hroot, hx0, _hx0norm⟩
  let δ := targetSourceNeighborhoodScale κ c t eta z
  let s := localBox x0 δ 1
  have hδ : 0 < δ := by
    simpa [δ] using (targetSourceNeighborhoodScale_pos
      (κ := κ) (c := c) (t := t) (z := z) heta)
  have hx0B : radiusSquared x0 ≤ targetPreimageRadiusBudget c t z := by
    simpa [targetPreimageRadiusBudget] using hx0
  have hmass := (standardGaussianMeasure_localBox_bounds
    (x0 := x0) (ε := δ) (R := 1)
    (B0 := targetPreimageRadiusBudget c t z) hδ (by norm_num) hx0B).1
  have hkernel : nearbyKernelLowerBound c t (2 * eta ^ 2) *
      standardGaussianMeasure s ≤ posteriorDenominator κ c t z := by
    apply local_mass_mul_kernelLower_le_posteriorDenominator z
      (measurableSet_localBox x0 δ 1)
    intro y hy
    apply nearbyKernelLowerBound_le_posteriorAdditiveKernel hc.1 ht.2
    apply radiusSquared_target_sub_center_le heta hroot hx0B
    simpa [s, δ] using hy
  unfold targetDependentDenominatorLower
  change nearbyKernelLowerBound c t (2 * eta ^ 2) *
      (localGaussianDensityLower (targetPreimageRadiusBudget c t z) δ 1 *
        ENNReal.ofReal (4 * δ ^ 2)) ≤ _
  have hmass' :
      localGaussianDensityLower (targetPreimageRadiusBudget c t z) δ 1 *
          ENNReal.ofReal (4 * δ ^ 2) ≤ standardGaussianMeasure s := by
    simpa [s] using hmass
  exact (mul_le_mul_right hmass' _).trans hkernel

theorem targetDependentDenominatorLower_pos
    {κ c t eta : ℝ} (hc : 0 < c) (ht : t < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < targetDependentDenominatorLower κ c t eta z := by
  have hδ := targetSourceNeighborhoodScale_pos
    (κ := κ) (c := c) (t := t) (z := z) heta
  unfold targetDependentDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  rw [ENNReal.mul_pos_iff, ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    exact posteriorKernelReal_pos hc ht
  constructor
  · rw [ENNReal.ofReal_pos]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) (Real.exp_pos _)
  · rw [ENNReal.ofReal_pos]
    nlinarith

theorem targetDependentDenominatorLower_ne_top
    (κ c t eta : ℝ) (z : ℝ × ℝ) :
    targetDependentDenominatorLower κ c t eta z ≠ ∞ := by
  unfold targetDependentDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem targetDependentDenominatorLower_toReal_pos
    {κ c t eta : ℝ} (hc : 0 < c) (ht : t < 1)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    0 < (targetDependentDenominatorLower κ c t eta z).toReal := by
  exact ENNReal.toReal_pos
    (ne_of_gt (targetDependentDenominatorLower_pos hc ht heta z))
    (targetDependentDenominatorLower_ne_top κ c t eta z)

/-- Real-valued denominator floor with explicit target-radius degradation. -/
theorem targetDependentDenominatorLower_toReal_le
    {κ c t eta : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hgap : contractedIdentityCoefficient c t ≠ t)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    (targetDependentDenominatorLower κ c t eta z).toReal ≤
      posteriorDenominatorReal κ c t z := by
  unfold posteriorDenominatorReal
  exact ENNReal.toReal_mono
    (ne_of_lt (posteriorDenominator_lt_top hc.1 ht.2 z))
    (targetDependentDenominatorLower_le hc ht hgap heta z)

end

end VPSP.RadialTwistOUContractedLocalDenominator

#print axioms VPSP.RadialTwistOUContractedLocalDenominator.affineRadialTwist_local_lipschitz
#print axioms VPSP.RadialTwistOUContractedLocalDenominator.localBox_maps_to_likelihood_ball
#print axioms VPSP.RadialTwistOUContractedLocalDenominator.exists_bounded_preimage_with_local_output_control
#print axioms VPSP.RadialTwistOUContractedLocalDenominator.targetDependentDenominatorLower_le
#print axioms VPSP.RadialTwistOUContractedLocalDenominator.targetDependentDenominatorLower_toReal_le
