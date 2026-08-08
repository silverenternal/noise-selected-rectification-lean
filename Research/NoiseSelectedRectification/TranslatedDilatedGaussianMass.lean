import Research.NoiseSelectedRectification.RadialTwistOUCoreBoundaryLayer
import Research.NoiseSelectedRectification.GaussianRadialTwistProbability

/-!
# Translated and dilated planar Gaussian mass

This module uses a product box compatible with the boundary-layer chart
`x = x₀ + ε ξ`.  It proves exact two-dimensional Lebesgue `ε²` scaling and,
for `0 < ε ≤ 1`, standard-Gaussian mass bounds with constants independent of
`ε`.  This is a local mass statement, not an endpoint posterior quotient.
-/

namespace VPSP.TranslatedDilatedGaussianMass

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUCoreBoundaryLayer

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Fixed ξ-chart box `[-R,R]²`. -/
def xiBox (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R

/-- Coordinate box of half-width `εR` around `x₀`. -/
def localBox (x0 : ℝ × ℝ) (ε R : ℝ) : Set (ℝ × ℝ) :=
  Icc (x0.1 - ε * R) (x0.1 + ε * R) ×ˢ
    Icc (x0.2 - ε * R) (x0.2 + ε * R)

theorem measurableSet_localBox (x0 : ℝ × ℝ) (ε R : ℝ) :
    MeasurableSet (localBox x0 ε R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem mem_localBox_iff {x0 y : ℝ × ℝ} {ε R : ℝ} :
    y ∈ localBox x0 ε R ↔
      x0.1 - ε * R ≤ y.1 ∧ y.1 ≤ x0.1 + ε * R ∧
      x0.2 - ε * R ≤ y.2 ∧ y.2 ≤ x0.2 + ε * R := by
  simp only [localBox, mem_prod, mem_Icc]
  tauto

/-- Exact compatibility with the source boundary-layer parametrization. -/
theorem add_smul_mem_localBox_iff {x0 ξ : ℝ × ℝ} {ε R : ℝ}
    (hε : 0 < ε) :
    x0 + ε • ξ ∈ localBox x0 ε R ↔ ξ ∈ xiBox R := by
  simp only [mem_localBox_iff, xiBox, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨h1l, h1u, h2l, h2u⟩
    constructor
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;> nlinarith

/-- Exact planar volume scaling: `volume = 4 R² ε²`. -/
theorem volume_localBox {x0 : ℝ × ℝ} {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    volume (localBox x0 ε R) = ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) := by
  unfold localBox
  rw [Measure.volume_eq_prod]
  rw [Measure.prod_prod]
  rw [Real.volume_Icc, Real.volume_Icc]
  rw [show x0.1 + ε * R - (x0.1 - ε * R) = 2 * ε * R by ring]
  rw [show x0.2 + ε * R - (x0.2 - ε * R) = 2 * ε * R by ring]
  have hp : 0 ≤ 2 * ε * R := mul_nonneg (mul_nonneg (by norm_num) hε) hR
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  ring

/-- Radius budget retaining the actual dilation `ε`. -/
def localRadiusUpper (B0 ε R : ℝ) : ℝ :=
  2 * (B0 + 2 * ε ^ 2 * R ^ 2)

theorem radiusSquared_le_localRadiusUpper {x0 y : ℝ × ℝ} {ε R B0 : ℝ}
    (hε : 0 < ε) (_hR : 0 ≤ R) (hx0 : radiusSquared x0 ≤ B0)
    (hy : y ∈ localBox x0 ε R) :
    radiusSquared y ≤ localRadiusUpper B0 ε R := by
  let ξ : ℝ × ℝ := ((y.1 - x0.1) / ε, (y.2 - x0.2) / ε)
  have hrepr : y = x0 + ε • ξ := by
    ext <;> simp [ξ, smul_eq_mul] <;> field_simp <;> ring
  have hξ : ξ ∈ xiBox R := by
    rw [← add_smul_mem_localBox_iff hε, ← hrepr]
    exact hy
  have hξrad : radiusSquared ξ ≤ 2 * R ^ 2 := by
    rcases hξ with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    have h1 : ξ.1 ^ 2 ≤ R ^ 2 := by nlinarith
    have h2 : ξ.2 ^ 2 ≤ R ^ 2 := by nlinarith
    unfold radiusSquared
    linarith
  rw [hrepr]
  unfold radiusSquared localRadiusUpper at *
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [sq_nonneg (x0.1 - ε * ξ.1), sq_nonneg (x0.2 - ε * ξ.2)]

def localGaussianDensityLower (B0 ε R : ℝ) : ENNReal :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) *
    Real.exp (-localRadiusUpper B0 ε R / 2))

def localGaussianDensityUpper : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹)

theorem localGaussianDensityLower_le {x0 y : ℝ × ℝ} {ε R B0 : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hx0 : radiusSquared x0 ≤ B0)
    (hy : y ∈ localBox x0 ε R) :
    localGaussianDensityLower B0 ε R ≤ standardGaussianDensity y := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hr := radiusSquared_le_localRadiusUpper hε hR hx0 hy
    linarith
  · exact (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le

theorem standardGaussianDensity_le_localUpper (y : ℝ × ℝ) :
    standardGaussianDensity y ≤ localGaussianDensityUpper := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right
  · exact (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le
  · rw [Real.exp_le_one_iff]
    unfold radiusSquared
    nlinarith [sq_nonneg y.1, sq_nonneg y.2]

/-- First mass sandwich, retaining the sharper ε-dependent lower density. -/
theorem standardGaussianMeasure_localBox_bounds {x0 : ℝ × ℝ} {ε R B0 : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hx0 : radiusSquared x0 ≤ B0) :
    localGaussianDensityLower B0 ε R * ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) ≤
      standardGaussianMeasure (localBox x0 ε R) ∧
    standardGaussianMeasure (localBox x0 ε R) ≤
      localGaussianDensityUpper * ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) := by
  have hbox := measurableSet_localBox x0 ε R
  have hvol := volume_localBox (x0 := x0) hε.le hR
  unfold standardGaussianMeasure
  rw [withDensity_apply _ hbox]
  constructor
  · rw [← hvol, ← setLIntegral_const (localBox x0 ε R)]
    exact setLIntegral_mono' hbox fun y hy =>
      localGaussianDensityLower_le hε hR hx0 hy
  · rw [← hvol, ← setLIntegral_const (localBox x0 ε R)]
    exact setLIntegral_mono' hbox fun y _ => standardGaussianDensity_le_localUpper y

/-- ε-independent radius budget for `0 ≤ ε ≤ 1`. -/
def unitScaleRadiusUpper (B0 R : ℝ) : ℝ := 2 * (B0 + 2 * R ^ 2)

def unitScaleGaussianDensityLower (B0 R : ℝ) : ENNReal :=
  ENNReal.ofReal (((2 * Real.pi)⁻¹) *
    Real.exp (-unitScaleRadiusUpper B0 R / 2))

def localMassLowerConstant (B0 R : ℝ) : ENNReal :=
  unitScaleGaussianDensityLower B0 R * ENNReal.ofReal (4 * R ^ 2)

def localMassUpperConstant (R : ℝ) : ENNReal :=
  localGaussianDensityUpper * ENNReal.ofReal (4 * R ^ 2)

theorem unitScaleGaussianDensityLower_le_local {ε R B0 : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    unitScaleGaussianDensityLower B0 R ≤ localGaussianDensityLower B0 ε R := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hεsq : ε ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self hε0 hε1]
    have hmul : ε ^ 2 * R ^ 2 ≤ R ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hεsq (sq_nonneg R)
    unfold unitScaleRadiusUpper localRadiusUpper
    linarith
  · exact (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le

theorem localBox_volume_factorization {x0 : ℝ × ℝ} {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 0 ≤ R) :
    volume (localBox x0 ε R) =
      ENNReal.ofReal (4 * R ^ 2) * ENNReal.ofReal (ε ^ 2) := by
  rw [volume_localBox hε hR]
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg R))]
  congr 1
  ring

/-- Uniform-in-ε local Gaussian mass scaling on `0 < ε ≤ 1`. -/
theorem standardGaussianMeasure_localBox_epsilon_sq_bounds
    {x0 : ℝ × ℝ} {ε R B0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R)
    (hx0 : radiusSquared x0 ≤ B0) :
    localMassLowerConstant B0 R * ENNReal.ofReal (ε ^ 2) ≤
      standardGaussianMeasure (localBox x0 ε R) ∧
    standardGaussianMeasure (localBox x0 ε R) ≤
      localMassUpperConstant R * ENNReal.ofReal (ε ^ 2) := by
  have hbounds := standardGaussianMeasure_localBox_bounds hε0 hR hx0
  have hfactor := localBox_volume_factorization (x0 := x0) hε0.le hR
  have hvolume := volume_localBox (x0 := x0) hε0.le hR
  have hfactor' : ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) =
      ENNReal.ofReal (4 * R ^ 2) * ENNReal.ofReal (ε ^ 2) := by
    rw [← hvolume, hfactor]
  constructor
  · unfold localMassLowerConstant
    calc
      unitScaleGaussianDensityLower B0 R * ENNReal.ofReal (4 * R ^ 2) *
          ENNReal.ofReal (ε ^ 2) =
        unitScaleGaussianDensityLower B0 R *
          ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) := by
            rw [mul_assoc, hfactor']
      _ ≤ localGaussianDensityLower B0 ε R *
          ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) :=
        mul_le_mul_left (unitScaleGaussianDensityLower_le_local hε0.le hε1) _
      _ ≤ standardGaussianMeasure (localBox x0 ε R) := hbounds.1
  · unfold localMassUpperConstant
    calc
      standardGaussianMeasure (localBox x0 ε R) ≤
          localGaussianDensityUpper * ENNReal.ofReal (4 * ε ^ 2 * R ^ 2) := hbounds.2
      _ = localGaussianDensityUpper * ENNReal.ofReal (4 * R ^ 2) *
          ENNReal.ofReal (ε ^ 2) := by
        rw [hfactor']
        exact (mul_assoc _ _ _).symm

theorem localMassLowerConstant_pos {B0 R : ℝ} (hR : 0 < R) :
    0 < localMassLowerConstant B0 R := by
  unfold localMassLowerConstant unitScaleGaussianDensityLower
  rw [ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) (Real.exp_pos _)
  · rw [ENNReal.ofReal_pos]
    nlinarith

theorem localMassUpperConstant_pos {R : ℝ} (hR : 0 < R) :
    0 < localMassUpperConstant R := by
  unfold localMassUpperConstant localGaussianDensityUpper
  rw [ENNReal.mul_pos_iff]
  constructor
  · rw [ENNReal.ofReal_pos]
    exact inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  · rw [ENNReal.ofReal_pos]
    nlinarith

end

end VPSP.TranslatedDilatedGaussianMass

#print axioms VPSP.TranslatedDilatedGaussianMass.add_smul_mem_localBox_iff
#print axioms VPSP.TranslatedDilatedGaussianMass.volume_localBox
#print axioms VPSP.TranslatedDilatedGaussianMass.standardGaussianMeasure_localBox_epsilon_sq_bounds
#print axioms VPSP.TranslatedDilatedGaussianMass.localMassLowerConstant_pos
