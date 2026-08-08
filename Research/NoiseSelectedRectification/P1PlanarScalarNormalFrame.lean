import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Implicit
import Research.NoiseSelectedRectification.P1RectangularNormalGram

/-!
# Canonical normal frame for nonlinear scalar plane submersions

This module derives a measurable normal direction directly from the derivative
of an arbitrary `C¹` scalar map on a finite-dimensional Euclidean plane. It
does not assume a pre-existing tangent--normal chart and it does not invoke a
coarea formula. The result is intentionally codimension one: it supplies the
normal-frame/Gram half of a future clean-fibre bridge, while chart extraction,
normal injectivity radius, and nonlinear coarea disintegration remain separate
obligations.
-/

namespace VPSP.P1PlanarScalarNormalFrame

open Filter Topology
open VPSP.P1RectangularNormalGram

noncomputable section

/-- The Euclidean two-plane, written in the `Fin 2 -> R` form required by
Mathlib's inner-product and rectangular-Gram APIs. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The derivative gradient obtained by Riesz representation. -/
def planeGradient (f : Plane → ℝ) (x : Plane) : Plane :=
  (fderiv ℝ f x).adjoint (1 : ℝ)

/-- The positive normal singular scale of a scalar plane derivative. -/
def planeNormalScale (f : Plane → ℝ) (x : Plane) : ℝ :=
  ‖planeGradient f x‖

/-- The canonical unit normal frame. It is defined pointwise; continuity is
proved only under the stated noncriticality condition. -/
def planeNormalFrame (f : Plane → ℝ) (x : Plane) : Plane :=
  (planeNormalScale f x)⁻¹ • planeGradient f x

/-- Restriction of the actual derivative to its canonical normal line. -/
def planeNormalRestriction (f : Plane → ℝ) (x : Plane) : ℝ →L[ℝ] ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight
    ((fderiv ℝ f x) (planeNormalFrame f x))

@[simp] theorem planeNormalRestriction_apply (f : Plane → ℝ) (x : Plane) (r : ℝ) :
    planeNormalRestriction f x r = r * (fderiv ℝ f x) (planeNormalFrame f x) := by
  simp [planeNormalRestriction, smul_eq_mul]

/-- The derivative applied to its Riesz gradient is exactly the squared normal
scale. This is the intrinsic Gram identity before any coordinate chart is
chosen. -/
theorem fderiv_apply_planeGradient (f : Plane → ℝ) (x : Plane) :
    (fderiv ℝ f x) (planeGradient f x) = planeNormalScale f x ^ 2 := by
  let A : Plane →L[ℝ] ℝ := fderiv ℝ f x
  have hadjoint := A.adjoint_inner_right (A.adjoint (1 : ℝ)) (1 : ℝ)
  change A (A.adjoint (1 : ℝ)) = ‖A.adjoint (1 : ℝ)‖ ^ 2
  simpa using hadjoint.symm

/-- A noncritical scalar derivative turns the normalized Riesz gradient into
a true unit normal direction with positive derivative scale. -/
theorem fderiv_apply_planeNormalFrame
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (fderiv ℝ f x) (planeNormalFrame f x) = planeNormalScale f x := by
  rw [planeNormalFrame, map_smul, fderiv_apply_planeGradient]
  change (planeNormalScale f x)⁻¹ * planeNormalScale f x ^ 2 = planeNormalScale f x
  field_simp [ne_of_gt hscale]

/-- The normal frame is unit length in the actual Euclidean Hilbert structure,
not merely a nonzero coordinate vector. -/
theorem norm_planeNormalFrame_eq_one
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    ‖planeNormalFrame f x‖ = 1 := by
  rw [planeNormalFrame, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hscale)]
  change (planeNormalScale f x)⁻¹ * ‖planeGradient f x‖ = 1
  rw [show ‖planeGradient f x‖ = planeNormalScale f x by rfl]
  field_simp [ne_of_gt hscale]

/-- A global `C¹` scalar submersion has a continuous, hence Borel, canonical
normal frame. The assumptions concern only the true derivative of `f`; no
normal coordinate chart or coarea density is supplied as data. -/
theorem continuous_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (hnoncritical : ∀ x, 0 < planeNormalScale f x) :
    Continuous (planeNormalFrame f) := by
  have hfderiv : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv one_ne_zero
  have hadjoint : Continuous (ContinuousLinearMap.adjoint :
      (Plane →L[ℝ] ℝ) → (ℝ →L[ℝ] Plane)) :=
    ContinuousLinearMap.adjoint.continuous
  have hgradient : Continuous (planeGradient f) := by
    unfold planeGradient
    exact ((hadjoint.comp hfderiv).clm_apply continuous_const)
  have hscale : Continuous (planeNormalScale f) := by
    exact hgradient.norm
  unfold planeNormalFrame
  exact (hscale.inv₀ fun x => (hnoncritical x).ne').smul hgradient

/-- For a `C²` scalar planar submersion, the Riesz gradient is `C¹`. This is
the regularity upgrade needed before a derived normal direction can enter a
differentiable tube map; continuity alone would not be enough. -/
theorem contDiff_planeGradient
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (planeGradient f) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hadjoint : ContDiff ℝ 1 (ContinuousLinearMap.adjoint :
      (Plane →L[ℝ] ℝ) → (ℝ →L[ℝ] Plane)) :=
    ((ContinuousLinearMap.adjoint :
      (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (ℝ →L[ℝ] Plane))).contDiff
  unfold planeGradient
  exact ((hadjoint.comp hfderiv).clm_apply contDiff_const)

/-- The canonical unit normal of a globally noncritical `C²` scalar planar
submersion is itself `C¹`. The inverse scale is justified by the true
noncriticality certificate, not by a convention that normalisation is smooth
at a zero gradient. -/
theorem contDiff_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f)
    (hnoncritical : ∀ x, 0 < planeNormalScale f x) :
    ContDiff ℝ 1 (planeNormalFrame f) := by
  have hgradient : ContDiff ℝ 1 (planeGradient f) :=
    contDiff_planeGradient f hf
  have hgradient_ne : ∀ x, planeGradient f x ≠ 0 := by
    intro x hzero
    have hnorm : planeNormalScale f x = 0 := by
      unfold planeNormalScale
      rw [hzero, norm_zero]
    linarith [hnoncritical x]
  have hscale : ContDiff ℝ 1 (planeNormalScale f) := by
    unfold planeNormalScale
    exact hgradient.norm ℝ hgradient_ne
  unfold planeNormalFrame
  exact (hscale.inv fun x => (hnoncritical x).ne').smul hgradient

/-- The canonical normal frame is already `C¹` **locally** at one
noncritical point.  This is stronger than merely restricting the global
submersion theorem: a clean-fibre application need not assume that a scalar
residual has no critical points elsewhere in the ambient plane.  The
normalization is justified by the actual positive scale at `x`, so this does
not make a smoothness claim at a vanishing gradient. -/
theorem contDiffAt_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Plane) (hscale : 0 < planeNormalScale f x) :
    ContDiffAt ℝ 1 (planeNormalFrame f) x := by
  have hgradient : ContDiffAt ℝ 1 (planeGradient f) x :=
    (contDiff_planeGradient f hf).contDiffAt
  have hgradient_ne : planeGradient f x ≠ 0 := by
    intro hzero
    have hnorm : planeNormalScale f x = 0 := by
      unfold planeNormalScale
      rw [hzero, norm_zero]
    linarith
  have hnormalScale : ContDiffAt ℝ 1 (planeNormalScale f) x := by
    unfold planeNormalScale
    exact hgradient.norm ℝ hgradient_ne
  unfold planeNormalFrame
  exact (hnormalScale.inv (ne_of_gt hscale)).smul hgradient

/-- Local version of the frame construction. A clean fibre only needs a
noncritical open neighbourhood, not a global submersion assumption; on every
such set the derived frame is continuous. -/
theorem continuousOn_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (s : Set Plane)
    (hnoncritical : ∀ x ∈ s, 0 < planeNormalScale f x) :
    ContinuousOn (planeNormalFrame f) s := by
  have hfderiv : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv one_ne_zero
  have hadjoint : Continuous (ContinuousLinearMap.adjoint :
      (Plane →L[ℝ] ℝ) → (ℝ →L[ℝ] Plane)) :=
    ContinuousLinearMap.adjoint.continuous
  have hgradient : Continuous (planeGradient f) := by
    unfold planeGradient
    exact ((hadjoint.comp hfderiv).clm_apply continuous_const)
  have hscale : Continuous (planeNormalScale f) := by
    exact hgradient.norm
  unfold planeNormalFrame
  exact (hscale.continuousOn.inv₀ fun x hx => (hnoncritical x hx).ne').smul
    hgradient.continuousOn

/-- Borel measurability of the same intrinsic normal frame. This is the
measurable-frame component needed before any countable atlas can be assembled. -/
theorem measurable_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (hnoncritical : ∀ x, 0 < planeNormalScale f x) :
    Measurable (planeNormalFrame f) :=
  (continuous_planeNormalFrame f hf hnoncritical).measurable

/-- The derivative along the canonical normal line is the strictly positive
normal singular scale. This is a derived nonlinear local statement for every
`C¹` scalar submersion, independent of a chosen coordinate graph. -/
theorem hasDerivAt_along_planeNormalFrame
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Plane) (hscale : 0 < planeNormalScale f x) :
    HasDerivAt
      (fun r : ℝ => f (x + r • planeNormalFrame f x))
      (planeNormalScale f x) 0 := by
  have hline : HasDerivAt
      (fun r : ℝ => x + r • planeNormalFrame f x)
      (planeNormalFrame f x) 0 := by
    simpa using
      ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const (planeNormalFrame f x)).const_add x
  have hderiv : HasFDerivAt f (fderiv ℝ f x) x :=
    hf.differentiable_one.differentiableAt.hasFDerivAt
  have hderivAt : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • planeNormalFrame f x) := by
    simpa using hderiv
  have hcomp : HasDerivAt
      (f ∘ fun r : ℝ => x + r • planeNormalFrame f x)
      (planeNormalScale f x) 0 := by
    simpa [fderiv_apply_planeNormalFrame f x hscale] using
      hderivAt.comp_hasDerivAt 0 hline
  simpa [Function.comp_def] using hcomp

/-- The actual derivative restricted to the derived normal line is injective.
This is the finite-rank condition required by the existing rectangular Gram
module, obtained from clean noncriticality rather than placed in a chart
structure. -/
theorem planeNormalRestriction_injective
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    Function.Injective (planeNormalRestriction f x) := by
  intro r s hrs
  have hvalue : r * planeNormalScale f x = s * planeNormalScale f x := by
    simpa [planeNormalRestriction_apply,
      fderiv_apply_planeNormalFrame f x hscale] using hrs
  nlinarith

/-- The existing rectangular Gram factor is strictly positive on the
canonical normal line. This connects the derived measurable frame to the
correct `sqrt(det(A* A))` factor without replacing it by an ambient chart
determinant. -/
theorem normalGramFactor_planeNormalRestriction_pos
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    0 < normalGramFactor (planeNormalRestriction f x) := by
  exact normalGramFactor_pos_of_injective (planeNormalRestriction f x)
    (planeNormalRestriction_injective f x hscale)

/-- In codimension one the rectangular Gram factor of the actual normal
restriction is exactly the derived normal scale. Thus the `pi / J` factor is
identified from the derivative itself, rather than supplied as an unrelated
chart determinant. -/
theorem normalGramFactor_planeNormalRestriction_eq_normalScale
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    normalGramFactor (planeNormalRestriction f x) = planeNormalScale f x := by
  rw [normalGramFactor_eq_abs_det_square]
  unfold planeNormalRestriction
  rw [ContinuousLinearMap.det_smulRight]
  simp [fderiv_apply_planeNormalFrame f x hscale, abs_of_pos hscale]

/-- The noncritical normal frame makes the actual scalar derivative surjective.
This is the intrinsic clean-fibre rank condition, proved from the derivative
rather than stored as a chart-side assumption. -/
theorem fderiv_range_eq_top_of_planeNormalFrame
    (f : Plane → ℝ) (x : Plane) (hscale : 0 < planeNormalScale f x) :
    (fderiv ℝ f x).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨(y / planeNormalScale f x) • planeNormalFrame f x, ?_⟩
  rw [LinearMap.map_smul]
  change (y / planeNormalScale f x) *
      (fderiv ℝ f x) (planeNormalFrame f x) = y
  rw [fderiv_apply_planeNormalFrame f x hscale]
  field_simp [ne_of_gt hscale]

/-- The local product chart supplied by Mathlib's finite-dimensional implicit
function theorem. Its target is the true residual coordinate times the actual
tangent kernel of `Df(x)`, so it is a derived local clean-fibre model and not
a coordinate chart inserted into a P1 structure. -/
noncomputable def planeScalarLocalProductChart
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Plane) (hscale : 0 < planeNormalScale f x) :
    OpenPartialHomeomorph Plane (ℝ × (fderiv ℝ f x).ker) :=
  (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph f
    (fderiv ℝ f x) (fderiv_range_eq_top_of_planeNormalFrame f x hscale)

/-- The derived local product chart is defined around the selected clean
point. -/
theorem mem_planeScalarLocalProductChart_source
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Plane) (hscale : 0 < planeNormalScale f x) :
    x ∈ (planeScalarLocalProductChart f hf x hscale).source := by
  unfold planeScalarLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).mem_implicitToOpenPartialHomeomorph_source
    (fderiv_range_eq_top_of_planeNormalFrame f x hscale)

/-- The first coordinate of the derived local chart is literally the original
nonlinear residual. This gives the required local clean-fibre straightening
without claiming a coarea or density disintegration theorem. -/
theorem planeScalarLocalProductChart_fst
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (x y : Plane) (hscale : 0 < planeNormalScale f x) :
    (planeScalarLocalProductChart f hf x hscale y).fst = f y := by
  unfold planeScalarLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph_fst
    (fderiv_range_eq_top_of_planeNormalFrame f x hscale) y

/-- The selected clean point is sent to its exact residual and zero tangent
coordinate. -/
theorem planeScalarLocalProductChart_apply_base
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Plane) (hscale : 0 < planeNormalScale f x) :
    planeScalarLocalProductChart f hf x hscale x =
      (f x, (0 : (fderiv ℝ f x).ker)) := by
  unfold planeScalarLocalProductChart
  exact (hf.hasStrictFDerivAt one_ne_zero).implicitToOpenPartialHomeomorph_self
    (fderiv_range_eq_top_of_planeNormalFrame f x hscale)

end

end VPSP.P1PlanarScalarNormalFrame

#print axioms VPSP.P1PlanarScalarNormalFrame.fderiv_apply_planeGradient
#print axioms VPSP.P1PlanarScalarNormalFrame.fderiv_apply_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.norm_planeNormalFrame_eq_one
#print axioms VPSP.P1PlanarScalarNormalFrame.continuous_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.contDiff_planeGradient
#print axioms VPSP.P1PlanarScalarNormalFrame.contDiff_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.contDiffAt_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.continuousOn_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.measurable_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.hasDerivAt_along_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.planeNormalRestriction_injective
#print axioms VPSP.P1PlanarScalarNormalFrame.normalGramFactor_planeNormalRestriction_pos
#print axioms VPSP.P1PlanarScalarNormalFrame.normalGramFactor_planeNormalRestriction_eq_normalScale
#print axioms VPSP.P1PlanarScalarNormalFrame.fderiv_range_eq_top_of_planeNormalFrame
#print axioms VPSP.P1PlanarScalarNormalFrame.mem_planeScalarLocalProductChart_source
#print axioms VPSP.P1PlanarScalarNormalFrame.planeScalarLocalProductChart_fst
#print axioms VPSP.P1PlanarScalarNormalFrame.planeScalarLocalProductChart_apply_base
