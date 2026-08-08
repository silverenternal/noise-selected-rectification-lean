import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Research.NoiseSelectedRectification.P1FiniteDimensionalSubmersionNormal

/-!
# Arbitrary finite-output normal Gram Jacobians

For a finite-dimensional residual map `A : E → F`, the coarea-normal
Jacobian is the volume factor of the *adjoint* map `A† : F → E`:

```text
J⊥(A) = sqrt(det(A A†)).
```

This file formalizes that identity for arbitrary finite-dimensional `F`; it
does not choose a frame or use a nonlinear area/coarea formula.  At a true
submersion point, the factor is positive and `A A†` is positive definite.
The corresponding normal vectors are exactly the columns of `A†`, whose
span was already identified with `(ker A)ᶜ` in the canonical-normal module.
-/

namespace VPSP.P1FiniteOutputNormalGram

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The frame-free normal Jacobian of a residual derivative.  The domain of
`A†` is the output/residual space, so the squared factor is literally
`det(A A†)`, even when `A : E → F` is rectangular. -/
def residualNormalGramFactor (A : E →L[ℝ] F) : ℝ :=
  normalGramFactor A.adjoint

/-- The factor is nonnegative without any rank assumption. -/
theorem residualNormalGramFactor_nonneg (A : E →L[ℝ] F) :
    0 ≤ residualNormalGramFactor A := by
  exact normalGramFactor_nonneg A.adjoint

/-- Exact arbitrary-finite-output Gram identity:
`J⊥(A)² = det(A A†)`.  This is the canonical `sqrt(det(A A*))` expression,
not the zero ambient `det(A† A)` which would arise when `A` has a kernel. -/
theorem residualNormalGramFactor_sq_eq_det_self_comp_adjoint (A : E →L[ℝ] F) :
    (residualNormalGramFactor A) ^ 2 = (A ∘L A.adjoint).det := by
  simpa [residualNormalGramFactor] using
    (normalGramFactor_sq_eq_det_adjoint_comp A.adjoint)

/-- Surjectivity of the residual derivative makes its adjoint injective.  The
proof uses the actual range condition, rather than adding an invertible Gram
matrix assumption. -/
theorem adjoint_injective_of_range_eq_top
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    Function.Injective A.adjoint := by
  intro u v huv
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨z, hz⟩ := (LinearMap.range_eq_top.mp hsubmersion) (u - v)
  have hz' : A z = u - v := by
    simpa only [ContinuousLinearMap.coe_coe] using hz
  have hadjoint : A.adjoint (u - v) = A.adjoint u - A.adjoint v := by
    exact A.adjoint.map_sub u v
  calc
    inner ℝ (u - v) (u - v) = inner ℝ (A z) (u - v) := by rw [hz']
    _ = inner ℝ z (A.adjoint (u - v)) := by
      exact (A.adjoint_inner_right z (u - v)).symm
    _ = inner ℝ z (A.adjoint u - A.adjoint v) := by rw [hadjoint]
    _ = 0 := by rw [huv, sub_self, inner_zero_right]

/-- A genuine submersion has strictly positive normal Gram Jacobian. -/
theorem residualNormalGramFactor_pos_of_submersion
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    0 < residualNormalGramFactor A := by
  exact normalGramFactor_pos_of_injective A.adjoint
    (adjoint_injective_of_range_eq_top A hsubmersion)

/-- At a true submersion, `A A†` has a strictly positive quadratic form on
every nonzero residual vector.  This is the intrinsic Gram positive
definiteness needed before any normal-frame or tube construction. -/
theorem self_comp_adjoint_positive_definite_of_submersion
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤)
    (y : F) (hy : y ≠ 0) :
    0 < inner ℝ y ((A ∘L A.adjoint) y) := by
  have hinjective := adjoint_injective_of_range_eq_top A hsubmersion
  have hqne : A.adjoint y ≠ 0 := by
    intro hzero
    apply hy
    exact hinjective (hzero.trans (map_zero A.adjoint).symm)
  have hnorm : 0 < ‖A.adjoint y‖ := norm_pos_iff.mpr hqne
  calc
    0 < ‖A.adjoint y‖ ^ 2 := sq_pos_of_pos hnorm
    _ = inner ℝ (A.adjoint y) (A.adjoint y) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ y (A (A.adjoint y)) := A.adjoint_inner_left (A.adjoint y) y
    _ = inner ℝ y ((A ∘L A.adjoint) y) := rfl

/-- Therefore the literal residual Gram determinant is strictly positive at
a submersion point. -/
theorem det_self_comp_adjoint_pos_of_submersion
    (A : E →L[ℝ] F) (hsubmersion : A.toLinearMap.range = ⊤) :
    0 < (A ∘L A.adjoint).det := by
  rw [← residualNormalGramFactor_sq_eq_det_self_comp_adjoint A]
  exact sq_pos_of_pos (residualNormalGramFactor_pos_of_submersion A hsubmersion)

/-- The nonlinear, frame-free `sqrt(det(DF DF†))` field. -/
def submersionResidualGramJacobian (f : E → F) (x : E) : ℝ :=
  residualNormalGramFactor (fderiv ℝ f x)

/-- The nonlinear Jacobian has the exact pointwise `DF DF†` identity for any
fixed finite output dimension. -/
theorem submersionResidualGramJacobian_sq
    (f : E → F) (x : E) :
    (submersionResidualGramJacobian f x) ^ 2 =
      ((fderiv ℝ f x) ∘L (fderiv ℝ f x).adjoint).det := by
  exact residualNormalGramFactor_sq_eq_det_self_comp_adjoint (fderiv ℝ f x)

/-- The nonlinear Jacobian is positive at every actual regular point. -/
theorem submersionResidualGramJacobian_pos
    (f : E → F) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    0 < submersionResidualGramJacobian f x := by
  exact residualNormalGramFactor_pos_of_submersion (fderiv ℝ f x) hsubmersion

/-- A local `C¹` submersion certificate combines the actual implicit-function
product chart with the intrinsic positive `sqrt(det(DF DF†))` Jacobian at
its base point.  This deliberately stops short of a nonlinear coarea claim:
the chart and the Jacobian are both genuine local objects, but no equality of
ambient and fibre integrals follows without a separately formalized area
formula and chart-overlap accounting. -/
theorem local_product_chart_with_residualGramJacobian
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hsubmersion : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    x ∈ (submersionLocalProductChart f hf x hsubmersion).source ∧
      submersionLocalProductChart f hf x hsubmersion x =
        (f x, (0 : (fderiv ℝ f x).ker)) ∧
      0 < submersionResidualGramJacobian f x ∧
      (submersionResidualGramJacobian f x) ^ 2 =
        ((fderiv ℝ f x) ∘L (fderiv ℝ f x).adjoint).det := by
  exact ⟨mem_submersionLocalProductChart_source f hf x hsubmersion,
    submersionLocalProductChart_apply_base f hf x hsubmersion,
    submersionResidualGramJacobian_pos f x hsubmersion,
    submersionResidualGramJacobian_sq f x⟩

/-- The existing canonical normal space is exactly the range of the same
adjoint map used by the Jacobian.  This ties the `AA†` factor to the actual
normal bundle rather than to an unrelated residual matrix. -/
theorem residualGram_normal_range_eq_canonicalNormalSpace
    (A : E →L[ℝ] F) :
    A.adjoint.toLinearMap.range = canonicalNormalSpace A := by
  have hadjoint : LinearMap.adjoint A.toLinearMap = A.adjoint.toLinearMap :=
    ContinuousLinearMap.adjoint_toLinearMap A
  rw [← hadjoint]
  exact (canonicalNormalSpace_eq_adjoint_range A).symm

end

end VPSP.P1FiniteOutputNormalGram

#print axioms VPSP.P1FiniteOutputNormalGram.residualNormalGramFactor_sq_eq_det_self_comp_adjoint
#print axioms VPSP.P1FiniteOutputNormalGram.adjoint_injective_of_range_eq_top
#print axioms VPSP.P1FiniteOutputNormalGram.residualNormalGramFactor_pos_of_submersion
#print axioms VPSP.P1FiniteOutputNormalGram.self_comp_adjoint_positive_definite_of_submersion
#print axioms VPSP.P1FiniteOutputNormalGram.det_self_comp_adjoint_pos_of_submersion
#print axioms VPSP.P1FiniteOutputNormalGram.submersionResidualGramJacobian_sq
#print axioms VPSP.P1FiniteOutputNormalGram.submersionResidualGramJacobian_pos
#print axioms VPSP.P1FiniteOutputNormalGram.local_product_chart_with_residualGramJacobian
