import Research.NoiseSelectedRectification.N1AffineCoupledJointMGF20260924

/-!
# Exact Gaussian law of every linear observable of the affine coupled law

The shear product representation and the independent-Gaussian sum theorem
give a measure-level result, including degenerate zero-variance cases.
-/

namespace VPSP.N1AffineCoupledLinearGaussianPushforward20260924

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.N1AffineNormalizedCoordinateLaw20260924
open VPSP.N1AffineCoupledShearProductLaw20260924
open VPSP.N1AffineCoupledCrossCovariance20260924

noncomputable section

/-- Variance of `s*a+r*t` under the explicit coupled law. -/
def affineLinearVariance (s r : ℝ) : ℝ≥0 :=
  ⟨s ^ 2 - s * r + r ^ 2 / 2, by
    nlinarith [sq_nonneg s, sq_nonneg (r - s)]⟩

theorem coe_affineLinearVariance (s r : ℝ) :
    (affineLinearVariance s r : ℝ) = s ^ 2 - s * r + r ^ 2 / 2 := rfl

def scaledFirstVariance (s : ℝ) : ℝ≥0 :=
  NNReal.mk (s ^ 2) (sq_nonneg s) * (1 / 2 : ℝ≥0)

def scaledSecondVariance (s r : ℝ) : ℝ≥0 :=
  NNReal.mk ((r - s) ^ 2) (sq_nonneg (r - s)) * (1 / 2 : ℝ≥0)

theorem scaledVariances_add_eq_affineLinearVariance (s r : ℝ) :
    scaledFirstVariance s + scaledSecondVariance s r =
      affineLinearVariance s r := by
  apply NNReal.eq
  change s ^ 2 * (1 / 2 : ℝ) + (r - s) ^ 2 * (1 / 2 : ℝ) =
    s ^ 2 - s * r + r ^ 2 / 2
  ring

theorem map_const_mul_fst_halfGaussianProd (s : ℝ) :
    Measure.map (fun p : ℝ × ℝ => s * p.1) halfGaussianProd =
      gaussianReal 0 (scaledFirstVariance s) := by
  calc
    Measure.map (fun p : ℝ × ℝ => s * p.1) halfGaussianProd =
        Measure.map (fun x : ℝ => s * x)
          (Measure.map Prod.fst halfGaussianProd) := by
      change Measure.map ((fun x : ℝ => s * x) ∘ Prod.fst)
        halfGaussianProd = _
      exact (Measure.map_map
        (μ := halfGaussianProd)
        (g := fun x : ℝ => s * x) (f := Prod.fst)
        (by fun_prop) measurable_fst).symm
    _ = Measure.map (fun x : ℝ => s * x) halfGaussian := by
      rw [measurePreserving_fst.map_eq]
    _ = gaussianReal 0 (scaledFirstVariance s) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      norm_num [scaledFirstVariance]

theorem map_const_mul_snd_halfGaussianProd (s r : ℝ) :
    Measure.map (fun p : ℝ × ℝ => (r - s) * p.2) halfGaussianProd =
      gaussianReal 0 (scaledSecondVariance s r) := by
  calc
    Measure.map (fun p : ℝ × ℝ => (r - s) * p.2) halfGaussianProd =
        Measure.map (fun x : ℝ => (r - s) * x)
          (Measure.map Prod.snd halfGaussianProd) := by
      change Measure.map ((fun x : ℝ => (r - s) * x) ∘ Prod.snd)
        halfGaussianProd = _
      exact (Measure.map_map
        (μ := halfGaussianProd)
        (g := fun x : ℝ => (r - s) * x) (f := Prod.snd)
        (by fun_prop) measurable_snd).symm
    _ = Measure.map (fun x : ℝ => (r - s) * x) halfGaussian := by
      rw [measurePreserving_snd.map_eq]
    _ = gaussianReal 0 (scaledSecondVariance s r) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      norm_num [scaledSecondVariance]

theorem map_linear_halfGaussianProd (s r : ℝ) :
    Measure.map (fun p : ℝ × ℝ => s * p.1 + (r - s) * p.2)
        halfGaussianProd =
      gaussianReal 0 (affineLinearVariance s r) := by
  let X : ℝ × ℝ → ℝ := fun p => s * p.1
  let Y : ℝ × ℝ → ℝ := fun p => (r - s) * p.2
  have hindep : IndepFun X Y halfGaussianProd := by
    exact indepFun_prod₀ (by fun_prop) (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hindep
    (map_const_mul_fst_halfGaussianProd s)
    (map_const_mul_snd_halfGaussianProd s r)
  change Measure.map (X + Y) halfGaussianProd = _
  rw [hsum, zero_add, scaledVariances_add_eq_affineLinearVariance]

/-- Exact pushforward law of every scalar linear observable. The statement
includes `affineLinearVariance s r = 0`, where `gaussianReal 0 0` is Dirac. -/
theorem map_affineNormalizedCoupled_linear_eq_gaussianReal (s r : ℝ) :
    Measure.map (fun p : ℝ × ℝ => s * p.1 + r * p.2)
        affineNormalizedCoupledMeasure =
      gaussianReal 0 (affineLinearVariance s r) := by
  let L : ℝ × ℝ → ℝ := fun p => s * p.1 + r * p.2
  let K : ℝ × ℝ → ℝ := fun p => s * p.1 + (r - s) * p.2
  have hcomp : K ∘ affineCoupledGaussianShear = L := by
    funext p
    dsimp [K, L, affineCoupledGaussianShear]
    ring
  calc
    Measure.map L affineNormalizedCoupledMeasure =
        Measure.map (K ∘ affineCoupledGaussianShear)
          affineNormalizedCoupledMeasure := by rw [hcomp]
    _ = Measure.map K
        (Measure.map affineCoupledGaussianShear
          affineNormalizedCoupledMeasure) := by
      exact (Measure.map_map
        (μ := affineNormalizedCoupledMeasure)
        (g := K) (f := affineCoupledGaussianShear)
        (by fun_prop) measurable_affineCoupledGaussianShear).symm
    _ = Measure.map K halfGaussianProd := by
      rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    _ = gaussianReal 0 (affineLinearVariance s r) :=
      map_linear_halfGaussianProd s r

theorem affineLinearVariance_eq_zero_iff (s r : ℝ) :
    affineLinearVariance s r = 0 ↔ s = 0 ∧ r = 0 := by
  rw [← NNReal.coe_eq_zero]
  simp only [coe_affineLinearVariance]
  constructor
  · intro h
    have hs : s = 0 := by nlinarith [sq_nonneg (r - s)]
    subst s
    constructor
    · rfl
    · nlinarith [sq_nonneg r]
  · rintro ⟨rfl, rfl⟩
    norm_num

end
end VPSP.N1AffineCoupledLinearGaussianPushforward20260924

#print axioms VPSP.N1AffineCoupledLinearGaussianPushforward20260924.scaledVariances_add_eq_affineLinearVariance
#print axioms VPSP.N1AffineCoupledLinearGaussianPushforward20260924.map_linear_halfGaussianProd
#print axioms VPSP.N1AffineCoupledLinearGaussianPushforward20260924.map_affineNormalizedCoupled_linear_eq_gaussianReal
#print axioms VPSP.N1AffineCoupledLinearGaussianPushforward20260924.affineLinearVariance_eq_zero_iff
