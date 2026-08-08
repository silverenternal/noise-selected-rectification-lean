import Mathlib.Analysis.Calculus.Deriv.Comp
import Research.NoiseSelectedRectification.P1FramedNormalTube
import Research.NoiseSelectedRectification.P1PlanarScalarNormalFrame

/-!
# Compatibility of a planar level-set base and the derived normal frame

The framed-tube lemma accepts a differentiable base and a differentiable
normal frame.  For a scalar residual these are not independent geometric
objects: a genuine base lying in one level set has tangent derivative in the
kernel of the true residual derivative, hence is orthogonal to the canonical
Riesz normal.

This file proves that compatibility directly.  It is still intentionally
local and codimension one: it does not construct a level-set parametrisation,
prove it is arc length, or turn orthonormal columns into a Hausdorff/coarea
formula.
-/

namespace VPSP.P1PlanarLevelSetFramedTube

open VPSP.P1PlanarScalarNormalFrame
open scoped RealInnerProductSpace

noncomputable section

/-- A base curve is a genuine level-set parametrisation only when the
equality is stated for the original residual, not its linearization. -/
def IsPlaneLevelBase (f : Plane → ℝ) (base : ℝ → Plane) (level : ℝ) : Prop :=
  ∀ s, f (base s) = level

/-- Differentiating the exact level-set identity forces the base tangent into
the kernel of the *actual* derivative at every parameter value. -/
theorem fderiv_apply_levelBaseDerivative_eq_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (base : ℝ → Plane) (level : ℝ) (hlevel : IsPlaneLevelBase f base level)
    (baseDerivative : ℝ → Plane) (s : ℝ)
    (hbase : HasDerivAt base (baseDerivative s) s) :
    (fderiv ℝ f (base s)) (baseDerivative s) = 0 := by
  have hconstant : HasDerivAt (f ∘ base) 0 s := by
    have heq : f ∘ base = fun _ : ℝ => level := by
      funext t
      exact hlevel t
    rw [heq]
    exact hasDerivAt_const s level
  have hfderiv : HasFDerivAt f (fderiv ℝ f (base s)) (base s) :=
    (hf.differentiable one_ne_zero (base s)).hasFDerivAt
  have hchain : HasDerivAt (f ∘ base)
      ((fderiv ℝ f (base s)) (baseDerivative s)) s := by
    simpa [Function.comp_def] using hfderiv.comp_hasDerivAt s hbase
  exact hchain.unique hconstant

/-- The Riesz normal derived from `DF` is orthogonal to the tangent of every
actual differentiable level-set base.  No tangent/normal orthogonality is
inserted into a chart structure. -/
theorem inner_planeNormalFrame_levelBaseDerivative_eq_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (base : ℝ → Plane) (level : ℝ) (hlevel : IsPlaneLevelBase f base level)
    (baseDerivative : ℝ → Plane) (s : ℝ)
    (hbase : HasDerivAt base (baseDerivative s) s) :
    @inner ℝ Plane _ (planeNormalFrame f (base s)) (baseDerivative s) = 0 := by
  have hkernel : (fderiv ℝ f (base s)) (baseDerivative s) = 0 :=
    fderiv_apply_levelBaseDerivative_eq_zero f hf base level hlevel baseDerivative s hbase
  have hgradient : @inner ℝ Plane _ (planeGradient f (base s)) (baseDerivative s) = 0 := by
    have hadjoint := (fderiv ℝ f (base s)).adjoint_inner_right
      (baseDerivative s) (1 : ℝ)
    change @inner ℝ Plane _ (planeGradient f (base s)) (baseDerivative s) = 0
    rw [real_inner_comm]
    simpa [planeGradient, hkernel] using hadjoint
  rw [planeNormalFrame, real_inner_smul_left, hgradient, mul_zero]

/-- The three exact local ingredients for a Hausdorff-normal tube are now
separated: a unit base tangent, the unit normal derived from `DF`, and their
derived orthogonality.  This theorem deliberately stops before asserting a
determinant: Lean's product-space norm is not automatically the Euclidean
Hausdorff coordinate metric, so that normalization must be proved separately.
-/
theorem levelBase_unit_tangent_normal_orthogonal
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (base : ℝ → Plane) (level : ℝ) (hlevel : IsPlaneLevelBase f base level)
    (baseDerivative : ℝ → Plane) (s : ℝ)
    (hbase : HasDerivAt base (baseDerivative s) s)
    (htangent : ‖baseDerivative s‖ = 1)
    (hscale : 0 < planeNormalScale f (base s)) :
    ‖planeNormalFrame f (base s)‖ = 1 ∧
      @inner ℝ Plane _ (planeNormalFrame f (base s)) (baseDerivative s) = 0 ∧
      ‖baseDerivative s‖ = 1 := by
  exact ⟨norm_planeNormalFrame_eq_one f (base s) hscale,
    inner_planeNormalFrame_levelBaseDerivative_eq_zero
      f hf base level hlevel baseDerivative s hbase,
    htangent⟩

/-- The literal two-column derivative induced by a planar tangent and normal.
The source is deliberately the ordinary `(s,v)` coordinate plane used by the
local tube/COV calculations; no product norm is being relabelled as Hausdorff
measure here. -/
def planeTangentNormalLinearMap (tangent normal : Plane) : ℝ × ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight tangent +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight normal

/-- The scalar-to-plane linear derivative associated with one tangent vector. -/
def planeTangentDerivative (tangent : Plane) : ℝ →L[ℝ] Plane :=
  (1 : ℝ →L[ℝ] ℝ).smulRight tangent

/-- The normal line field obtained from the canonical plane normal. It is a
linear map in the normal coordinate for each base parameter. -/
def planeNormalLineFrame (f : Plane → ℝ) (base : ℝ → Plane) :
    ℝ → (ℝ →L[ℝ] Plane) :=
  fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (planeNormalFrame f (base s))

@[simp] theorem planeTangentDerivative_apply (tangent : Plane) (r : ℝ) :
    planeTangentDerivative tangent r = r • tangent := by
  simp [planeTangentDerivative]

@[simp] theorem planeNormalLineFrame_apply
    (f : Plane → ℝ) (base : ℝ → Plane) (s r : ℝ) :
    planeNormalLineFrame f base s r = r • planeNormalFrame f (base s) := by
  simp [planeNormalLineFrame]

/-- A `C¹` level base composed with the `C¹` canonical normal produces a
`C¹` normal-line frame. This makes the framed-tube strict derivative usable
without treating the frame as independent input. -/
theorem contDiff_planeNormalLineFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f)
    (base : ℝ → Plane) (hbase : ContDiff ℝ 1 base)
    (hnoncritical : ∀ x, 0 < planeNormalScale f x) :
    ContDiff ℝ 1 (planeNormalLineFrame f base) := by
  have hnormal : ContDiff ℝ 1 (planeNormalFrame f) :=
    contDiff_planeNormalFrame f hf hnoncritical
  have hnormal_base : ContDiff ℝ 1 (fun s => planeNormalFrame f (base s)) :=
    hnormal.comp hbase
  change ContDiff ℝ 1 (fun s =>
    (ContinuousLinearMap.smulRightL ℝ ℝ Plane (1 : ℝ →L[ℝ] ℝ))
      (planeNormalFrame f (base s)))
  exact (ContinuousLinearMap.smulRightL ℝ ℝ Plane (1 : ℝ →L[ℝ] ℝ)).contDiff.comp
    hnormal_base

@[simp] theorem planeTangentNormalLinearMap_apply
    (tangent normal : Plane) (p : ℝ × ℝ) :
    planeTangentNormalLinearMap tangent normal p = p.1 • tangent + p.2 • normal := by
  simp [planeTangentNormalLinearMap]

/-- Unit orthogonal tangent and normal columns make the literal tube
derivative injective. This proves the nondegeneracy certificate required by
the framed strict-IFT lemma from geometry, rather than supplying a bare
equivalence. -/
theorem planeTangentNormalLinearMap_injective
    (tangent normal : Plane)
    (htangent : ‖tangent‖ = 1) (hnormal : ‖normal‖ = 1)
    (horthogonal : @inner ℝ Plane _ normal tangent = 0) :
    Function.Injective (planeTangentNormalLinearMap tangent normal) := by
  intro p q hpq
  have hzero : planeTangentNormalLinearMap tangent normal (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have htt : @inner ℝ Plane _ tangent tangent = 1 := by
    rw [real_inner_self_eq_norm_sq, htangent]
    norm_num
  have hnn : @inner ℝ Plane _ normal normal = 1 := by
    rw [real_inner_self_eq_norm_sq, hnormal]
    norm_num
  have horthogonal' : @inner ℝ Plane _ tangent normal = 0 := by
    rw [real_inner_comm]
    exact horthogonal
  have hfirst_inner := congrArg (fun z : Plane => @inner ℝ Plane _ tangent z) hzero
  have hsecond_inner := congrArg (fun z : Plane => @inner ℝ Plane _ normal z) hzero
  have hfirst : p.1 = q.1 := by
    simp only [planeTangentNormalLinearMap_apply, Prod.fst_sub, inner_add_right,
      inner_smul_right, htt, horthogonal', mul_one, mul_zero, add_zero,
      inner_zero_right] at hfirst_inner
    linarith
  have hsecond : p.2 = q.2 := by
    simp only [planeTangentNormalLinearMap_apply, Prod.snd_sub, inner_add_right,
      inner_smul_right, horthogonal, hnn, mul_zero, zero_add, mul_one,
      inner_zero_right] at hsecond_inner
    linarith
  exact Prod.ext hfirst hsecond

/-- In dimension two the injective orthonormal-column derivative is a
continuous linear equivalence. The proof uses the explicit finite-dimensional
dimension equality, not an unproved global tube assertion. -/
noncomputable def planeTangentNormalDerivativeEquiv
    (tangent normal : Plane)
    (htangent : ‖tangent‖ = 1) (hnormal : ‖normal‖ = 1)
    (horthogonal : @inner ℝ Plane _ normal tangent = 0) :
    (ℝ × ℝ) ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (planeTangentNormalLinearMap tangent normal)
    (LinearMap.ker_eq_bot_of_injective
      (planeTangentNormalLinearMap_injective tangent normal htangent hnormal horthogonal))
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod])).mp
        (planeTangentNormalLinearMap_injective tangent normal htangent hnormal horthogonal)))

/-- The constructed IFT equivalence has exactly the two geometric columns;
there is no basis-selected hidden replacement of the tangent or normal. -/
theorem coe_planeTangentNormalDerivativeEquiv
    (tangent normal : Plane)
    (htangent : ‖tangent‖ = 1) (hnormal : ‖normal‖ = 1)
    (horthogonal : @inner ℝ Plane _ normal tangent = 0) :
    (planeTangentNormalDerivativeEquiv tangent normal htangent hnormal horthogonal).toContinuousLinearMap =
      planeTangentNormalLinearMap tangent normal := by
  rfl

/-- The product-rule derivative of the actual base-plus-derived-normal tube
has precisely the geometric tangent/normal columns. -/
theorem framedNormalTubeDerivative_eq_planeTangentNormalLinearMap
    (f : Plane → ℝ) (base : ℝ → Plane) (s : ℝ) (tangent : Plane) :
    VPSP.P1FramedNormalTube.framedNormalTubeDerivative
      (planeTangentDerivative tangent) (planeNormalLineFrame f base s) =
      planeTangentNormalLinearMap tangent (planeNormalFrame f (base s)) := by
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  simp [VPSP.P1FramedNormalTube.framedNormalTubeDerivative,
    planeTangentNormalLinearMap, planeTangentDerivative, planeNormalLineFrame]

/-- The fully derived planar local tube has an invertible strict derivative
at every unit-speed, noncritical level-set point. The base tangent and normal
are both obtained from the same residual geometry, and the equivalence is the
explicit orthonormal-column map above. This is a local IFT certificate only,
not a Hausdorff/coarea statement. -/
theorem hasStrictFDerivAt_derivedPlanarLevelTube_zero
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f)
    (base : ℝ → Plane) (hbase : ContDiff ℝ 1 base)
    (level : ℝ) (hlevel : IsPlaneLevelBase f base level)
    (s : ℝ) (tangent : Plane)
    (htangent_deriv : HasDerivAt base tangent s)
    (htangent_unit : ‖tangent‖ = 1)
    (hnoncritical : ∀ x, 0 < planeNormalScale f x) :
    HasStrictFDerivAt
      (VPSP.P1FramedNormalTube.framedNormalTube base (planeNormalLineFrame f base))
      (planeTangentNormalDerivativeEquiv tangent (planeNormalFrame f (base s))
        htangent_unit (norm_planeNormalFrame_eq_one f (base s) (hnoncritical (base s)))
        (inner_planeNormalFrame_levelBaseDerivative_eq_zero
          f (hf.of_le (by norm_num)) base level hlevel (fun _ => tangent) s
          (by simpa using htangent_deriv))).toContinuousLinearMap
      (s, (0 : ℝ)) := by
  have hbase_strict : HasStrictFDerivAt base (planeTangentDerivative tangent) s :=
    hbase.contDiffAt.hasStrictFDerivAt' htangent_deriv.hasFDerivAt one_ne_zero
  have hframe_strict : HasStrictFDerivAt (planeNormalLineFrame f base)
      (fderiv ℝ (planeNormalLineFrame f base) s) s :=
    (contDiff_planeNormalLineFrame f hf base hbase hnoncritical).contDiffAt.hasStrictFDerivAt
      one_ne_zero
  have hproduct := VPSP.P1FramedNormalTube.hasStrictFDerivAt_framedNormalTube_zero
    base (planeNormalLineFrame f base) s (planeTangentDerivative tangent)
      (fderiv ℝ (planeNormalLineFrame f base) s) hbase_strict hframe_strict
  rw [framedNormalTubeDerivative_eq_planeTangentNormalLinearMap f base s tangent] at hproduct
  exact hproduct

end

end VPSP.P1PlanarLevelSetFramedTube

#print axioms VPSP.P1PlanarLevelSetFramedTube.fderiv_apply_levelBaseDerivative_eq_zero
#print axioms VPSP.P1PlanarLevelSetFramedTube.inner_planeNormalFrame_levelBaseDerivative_eq_zero
#print axioms VPSP.P1PlanarLevelSetFramedTube.levelBase_unit_tangent_normal_orthogonal
#print axioms VPSP.P1PlanarLevelSetFramedTube.planeTangentNormalLinearMap_injective
#print axioms VPSP.P1PlanarLevelSetFramedTube.planeTangentNormalDerivativeEquiv
#print axioms VPSP.P1PlanarLevelSetFramedTube.coe_planeTangentNormalDerivativeEquiv
#print axioms VPSP.P1PlanarLevelSetFramedTube.contDiff_planeNormalLineFrame
#print axioms VPSP.P1PlanarLevelSetFramedTube.framedNormalTubeDerivative_eq_planeTangentNormalLinearMap
#print axioms VPSP.P1PlanarLevelSetFramedTube.hasStrictFDerivAt_derivedPlanarLevelTube_zero
