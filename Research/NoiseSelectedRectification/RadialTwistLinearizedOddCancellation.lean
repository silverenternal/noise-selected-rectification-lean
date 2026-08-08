import Research.NoiseSelectedRectification.RadialTwistLocalPosteriorRescaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Odd cancellation of the linearized local numerator

The limiting kernel depends on the linear image only through its squared
Euclidean radius and is therefore even.  Multiplication by the same linear
image makes the vector integrand odd.  This file proves that its Bochner
integral vanishes on the symmetric boundary-layer box.
-/

namespace VPSP.RadialTwistLinearizedOddCancellation

open Set MeasureTheory
open scoped Pointwise
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistBoundaryLayerKernelProfile
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Linearized limiting local-numerator integrand for an arbitrary continuous
linear map `A`. -/
def linearizedOddIntegrand
    (c : ℝ) (x0 : ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (ξ : ℝ × ℝ) : ℝ × ℝ :=
  ((standardGaussianDensity x0).toReal *
      boundaryLayerGaussianProfile c (radiusSquared (A ξ))) • A ξ

theorem continuous_linearizedOddIntegrand
    (c : ℝ) (x0 : ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    Continuous (linearizedOddIntegrand c x0 A) := by
  unfold linearizedOddIntegrand boundaryLayerGaussianProfile radiusSquared
  fun_prop

/-- Compact support restriction supplies the Bochner integrability needed by
the cancellation argument. -/
theorem linearizedOddIntegrand_integrableOn_xiBox
    (c R : ℝ) (x0 : ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    IntegrableOn (linearizedOddIntegrand c x0 A) (xiBox R) volume := by
  exact (continuous_linearizedOddIntegrand c x0 A).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- The limiting integrand is genuinely odd: the profile is even and `A` is
linear. -/
theorem linearizedOddIntegrand_neg
    (c : ℝ) (x0 : ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (ξ : ℝ × ℝ) :
    linearizedOddIntegrand c x0 A (-ξ) =
      -linearizedOddIntegrand c x0 A ξ := by
  unfold linearizedOddIntegrand boundaryLayerGaussianProfile radiusSquared
  rw [map_neg]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_sq]
  exact smul_neg _ _

/-- The fixed chart is invariant under central reflection. -/
theorem neg_one_smul_xiBox (R : ℝ) :
    (-1 : ℝ) • xiBox R = xiBox R := by
  ext ξ
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  simp only [inv_neg, inv_one, neg_smul, one_smul]
  constructor
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨⟨by simpa using neg_le_neg h1u, by simpa using neg_le_neg h1l⟩,
      ⟨by simpa using neg_le_neg h2u, by simpa using neg_le_neg h2l⟩⟩
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨⟨by simpa using neg_le_neg h1u, by simpa using neg_le_neg h1l⟩,
      ⟨by simpa using neg_le_neg h2u, by simpa using neg_le_neg h2l⟩⟩

/-- Exact odd cancellation on the symmetric boundary-layer box.  The
density is frozen at `x0`, the kernel profile is even in `A ξ`, and the
vector response is linear in `ξ`. -/
theorem integral_linearizedOddIntegrand_xiBox_eq_zero
    (c R : ℝ) (x0 : ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (∫ ξ in xiBox R, linearizedOddIntegrand c x0 A ξ ∂volume) = 0 := by
  let I : ℝ × ℝ :=
    ∫ ξ in xiBox R, linearizedOddIntegrand c x0 A ξ ∂volume
  have hchange := Measure.setIntegral_comp_smul
    (volume : Measure (ℝ × ℝ)) (linearizedOddIntegrand c x0 A)
      (xiBox R) (by norm_num : (-1 : ℝ) ≠ 0)
  have hchange' :
      (∫ ξ in xiBox R, linearizedOddIntegrand c x0 A (-ξ) ∂volume) = I := by
    simpa [I, neg_one_smul_xiBox R] using hchange
  have hleft :
      (∫ ξ in xiBox R, linearizedOddIntegrand c x0 A (-ξ) ∂volume) = -I := by
    calc
      (∫ ξ in xiBox R, linearizedOddIntegrand c x0 A (-ξ) ∂volume) =
          ∫ ξ in xiBox R, -linearizedOddIntegrand c x0 A ξ ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        intro ξ _
        exact linearizedOddIntegrand_neg c x0 A ξ
      _ = -I := by rw [integral_neg]
  have hneg : -I = I := hleft.symm.trans hchange'
  change I = 0
  apply Prod.ext
  · have h := congrArg Prod.fst hneg
    simp only [Prod.fst_neg] at h
    change I.1 = 0
    linarith
  · have h := congrArg Prod.snd hneg
    simp only [Prod.snd_neg] at h
    change I.2 = 0
    linarith

/-- The project-specific specialization to the true derivative of the radial
twist. -/
theorem integral_affineRadialTwistDerivative_profile_eq_zero
    (κ c R : ℝ) (x0 : ℝ × ℝ) :
    (∫ ξ in xiBox R,
      ((standardGaussianDensity x0).toReal *
        boundaryLayerGaussianProfile c
          (radiusSquared (affineRadialTwistDerivative κ x0 ξ))) •
        affineRadialTwistDerivative κ x0 ξ ∂volume) = 0 := by
  exact integral_linearizedOddIntegrand_xiBox_eq_zero c R x0
    (affineRadialTwistDerivative κ x0)

end

end VPSP.RadialTwistLinearizedOddCancellation

#print axioms VPSP.RadialTwistLinearizedOddCancellation.linearizedOddIntegrand_integrableOn_xiBox
#print axioms VPSP.RadialTwistLinearizedOddCancellation.integral_linearizedOddIntegrand_xiBox_eq_zero
#print axioms VPSP.RadialTwistLinearizedOddCancellation.integral_affineRadialTwistDerivative_profile_eq_zero
