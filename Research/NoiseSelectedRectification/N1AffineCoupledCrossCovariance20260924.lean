import Research.NoiseSelectedRectification.N1AffineCoupledShearProductLaw20260924

/-!
# Exact mixed moment and covariance of the explicit affine coordinate law

The checked shear product law supplies two independent `N(0,1/2)` variables
`x=a+t` and `t`.  This file establishes all required `L²` and `L¹`
properties before deriving `E[a*t] = Cov(a,t) = -1/2`.
-/

namespace VPSP.N1AffineCoupledCrossCovariance20260924

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open VPSP.N1AffineNormalizedCoordinateLaw20260924
open VPSP.N1AffineCoupledShearProductLaw20260924

noncomputable section

def affineCoordinateA (p : ℝ × ℝ) : ℝ := p.1
def affineCoordinateT (p : ℝ × ℝ) : ℝ := p.2
def affineShearedA (p : ℝ × ℝ) : ℝ := p.1 - p.2

abbrev halfGaussian : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
abbrev halfGaussianProd : Measure (ℝ × ℝ) :=
  halfGaussian.prod halfGaussian

theorem memLp_two_id_halfGaussian : MemLp id 2 halfGaussian := by
  exact memLp_id_gaussianReal' 2 (by norm_num)

theorem memLp_two_fst_halfGaussianProd :
    MemLp (fun p : ℝ × ℝ => p.1) 2 halfGaussianProd := by
  exact memLp_two_id_halfGaussian.comp_fst halfGaussian

theorem memLp_two_snd_halfGaussianProd :
    MemLp (fun p : ℝ × ℝ => p.2) 2 halfGaussianProd := by
  exact memLp_two_id_halfGaussian.comp_snd halfGaussian

theorem memLp_two_affineShearedA_halfGaussianProd :
    MemLp affineShearedA 2 halfGaussianProd := by
  exact memLp_two_fst_halfGaussianProd.sub memLp_two_snd_halfGaussianProd

theorem memLp_two_affineCoordinateA :
    MemLp affineCoordinateA 2 affineNormalizedCoupledMeasure := by
  have hmap : MemLp affineShearedA 2
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_affineShearedA_halfGaussianProd
  have hcomp := hmap.comp_of_map
    measurable_affineCoupledGaussianShear.aemeasurable
  have hfun : affineShearedA ∘ affineCoupledGaussianShear =
      affineCoordinateA := by
    funext p
    change (p.1 + p.2) - p.2 = p.1
    exact add_sub_cancel_right _ _
  rw [← hfun]
  exact hcomp

theorem memLp_two_affineCoordinateT :
    MemLp affineCoordinateT 2 affineNormalizedCoupledMeasure := by
  have hmap : MemLp (fun p : ℝ × ℝ => p.2) 2
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_snd_halfGaussianProd
  have hcomp := hmap.comp_of_map
    measurable_affineCoupledGaussianShear.aemeasurable
  have hfun : (fun p : ℝ × ℝ => p.2) ∘ affineCoupledGaussianShear =
      affineCoordinateT := by
    funext p
    rfl
  rw [← hfun]
  exact hcomp

theorem integrable_affineCoordinateA :
    Integrable affineCoordinateA affineNormalizedCoupledMeasure :=
  memLp_two_affineCoordinateA.integrable one_le_two

theorem integrable_affineCoordinateT :
    Integrable affineCoordinateT affineNormalizedCoupledMeasure :=
  memLp_two_affineCoordinateT.integrable one_le_two

theorem integrable_affineCoordinateA_mul_affineCoordinateT :
    Integrable (affineCoordinateA * affineCoordinateT)
      affineNormalizedCoupledMeasure :=
  memLp_two_affineCoordinateA.integrable_mul memLp_two_affineCoordinateT

theorem covariance_affineShearedA_snd_halfGaussianProd :
    cov[affineShearedA, fun p : ℝ × ℝ => p.2;
      halfGaussianProd] = -(1 / 2 : ℝ) := by
  unfold affineShearedA
  rw [covariance_fun_sub_left memLp_two_fst_halfGaussianProd
    memLp_two_snd_halfGaussianProd memLp_two_snd_halfGaussianProd]
  have hcross :
      cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2;
        halfGaussianProd] = 0 := by
    simpa only [id_eq] using
      (covariance_fst_snd_prod memLp_two_id_halfGaussian
        memLp_two_id_halfGaussian)
  rw [hcross]
  rw [covariance_self memLp_two_snd_halfGaussianProd.aemeasurable]
  have hvariance :
      Var[fun p : ℝ × ℝ => p.2; halfGaussianProd] = (1 / 2 : ℝ) := by
    calc
      Var[fun p : ℝ × ℝ => p.2; halfGaussianProd] =
          Var[id; halfGaussian] := by
        simpa only [id_eq] using
          (measurePreserving_snd.variance_fun_comp
            memLp_two_id_halfGaussian.aemeasurable)
      _ = (1 / 2 : ℝ) := by exact variance_id_gaussianReal
  rw [hvariance]
  norm_num

/-- Exact cross covariance of the two literal coupled coordinates. -/
theorem covariance_affineCoordinateA_affineCoordinateT :
    cov[affineCoordinateA, affineCoordinateT;
      affineNormalizedCoupledMeasure] = -(1 / 2 : ℝ) := by
  have hAmap : AEStronglyMeasurable affineShearedA
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_affineShearedA_halfGaussianProd.aestronglyMeasurable
  have hTmap : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2)
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_snd_halfGaussianProd.aestronglyMeasurable
  have hmap := covariance_map_fun
    (X := affineShearedA)
    (Y := fun p : ℝ × ℝ => p.2)
    hAmap hTmap
    measurable_affineCoupledGaussianShear.aemeasurable
  rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod] at hmap
  have hAcomp : (fun p => affineShearedA
      (affineCoupledGaussianShear p)) = affineCoordinateA := by
    funext p
    change (p.1 + p.2) - p.2 = p.1
    exact add_sub_cancel_right _ _
  have hTcomp : (fun p : ℝ × ℝ =>
      (affineCoupledGaussianShear p).2) = affineCoordinateT := by
    funext p
    rfl
  rw [hAcomp, hTcomp] at hmap
  calc
    cov[affineCoordinateA, affineCoordinateT;
      affineNormalizedCoupledMeasure] =
        cov[affineShearedA, fun p : ℝ × ℝ => p.2;
          halfGaussianProd] := by
      exact hmap.symm
    _ = -(1 / 2 : ℝ) := covariance_affineShearedA_snd_halfGaussianProd

theorem integral_fst_halfGaussianProd :
    ∫ p : ℝ × ℝ, p.1 ∂halfGaussianProd = 0 := by
  calc
    (∫ p : ℝ × ℝ, p.1 ∂halfGaussianProd) =
        ∫ x, id x ∂Measure.map Prod.fst halfGaussianProd := by
      exact (integral_map measurable_fst.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    _ = ∫ x, id x ∂halfGaussian := by
      rw [measurePreserving_fst.map_eq]
    _ = 0 := integral_id_gaussianReal

theorem integral_snd_halfGaussianProd :
    ∫ p : ℝ × ℝ, p.2 ∂halfGaussianProd = 0 := by
  calc
    (∫ p : ℝ × ℝ, p.2 ∂halfGaussianProd) =
        ∫ t, id t ∂Measure.map Prod.snd halfGaussianProd := by
      exact (integral_map measurable_snd.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    _ = ∫ t, id t ∂halfGaussian := by
      rw [measurePreserving_snd.map_eq]
    _ = 0 := integral_id_gaussianReal

theorem integral_affineShearedA_halfGaussianProd :
    ∫ p, affineShearedA p ∂halfGaussianProd = 0 := by
  unfold affineShearedA
  rw [integral_sub
    (memLp_two_fst_halfGaussianProd.integrable (by norm_num))
    (memLp_two_snd_halfGaussianProd.integrable (by norm_num))]
  rw [integral_fst_halfGaussianProd, integral_snd_halfGaussianProd, sub_zero]

theorem integral_affineCoordinateA_eq_zero :
    ∫ p, affineCoordinateA p ∂affineNormalizedCoupledMeasure = 0 := by
  have hAmap : AEStronglyMeasurable affineShearedA
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_affineShearedA_halfGaussianProd.aestronglyMeasurable
  have hcomp : affineShearedA ∘ affineCoupledGaussianShear =
      affineCoordinateA := by
    funext p
    change (p.1 + p.2) - p.2 = p.1
    exact add_sub_cancel_right _ _
  calc
    (∫ p, affineCoordinateA p ∂affineNormalizedCoupledMeasure) =
        ∫ p, (affineShearedA ∘ affineCoupledGaussianShear) p ∂
          affineNormalizedCoupledMeasure := by rw [hcomp]
    _ =
        ∫ q, affineShearedA q ∂
          Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure := by
      exact (integral_map measurable_affineCoupledGaussianShear.aemeasurable
        hAmap).symm
    _ = ∫ q, affineShearedA q ∂halfGaussianProd := by
      rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    _ = 0 := integral_affineShearedA_halfGaussianProd

theorem integral_affineCoordinateT_eq_zero :
    ∫ p, affineCoordinateT p ∂affineNormalizedCoupledMeasure = 0 := by
  have hTmap : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2)
      (Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure) := by
    rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    exact memLp_two_snd_halfGaussianProd.aestronglyMeasurable
  have hcomp : (fun p : ℝ × ℝ => p.2) ∘
      affineCoupledGaussianShear = affineCoordinateT := by
    funext p
    rfl
  calc
    (∫ p, affineCoordinateT p ∂affineNormalizedCoupledMeasure) =
        ∫ p, ((fun q : ℝ × ℝ => q.2) ∘
          affineCoupledGaussianShear) p ∂affineNormalizedCoupledMeasure := by
      rw [hcomp]
    _ =
        ∫ q, q.2 ∂
          Measure.map affineCoupledGaussianShear affineNormalizedCoupledMeasure := by
      exact (integral_map measurable_affineCoupledGaussianShear.aemeasurable
        hTmap).symm
    _ = ∫ q, q.2 ∂halfGaussianProd := by
      rw [map_affineCoupledGaussianShear_normalizedCoupled_eq_gaussian_prod]
    _ = 0 := integral_snd_halfGaussianProd

/-- Exact mixed second moment of the two literal coupled coordinates. -/
theorem integral_affineCoordinateA_mul_affineCoordinateT_eq_neg_half :
    ∫ p, affineCoordinateA p * affineCoordinateT p ∂
      affineNormalizedCoupledMeasure = -(1 / 2 : ℝ) := by
  change (∫ p, (affineCoordinateA * affineCoordinateT) p ∂
    affineNormalizedCoupledMeasure) = -(1 / 2 : ℝ)
  have hcov := covariance_eq_sub memLp_two_affineCoordinateA
    memLp_two_affineCoordinateT
  rw [integral_affineCoordinateA_eq_zero,
    integral_affineCoordinateT_eq_zero, zero_mul, sub_zero] at hcov
  rw [← hcov]
  exact covariance_affineCoordinateA_affineCoordinateT

end
end VPSP.N1AffineCoupledCrossCovariance20260924

#print axioms VPSP.N1AffineCoupledCrossCovariance20260924.memLp_two_affineCoordinateA
#print axioms VPSP.N1AffineCoupledCrossCovariance20260924.memLp_two_affineCoordinateT
#print axioms VPSP.N1AffineCoupledCrossCovariance20260924.integrable_affineCoordinateA_mul_affineCoordinateT
#print axioms VPSP.N1AffineCoupledCrossCovariance20260924.covariance_affineCoordinateA_affineCoordinateT
#print axioms VPSP.N1AffineCoupledCrossCovariance20260924.integral_affineCoordinateA_mul_affineCoordinateT_eq_neg_half
