import Research.NoiseSelectedRectification.P2NSRSFrozenGramProjection

/-!
# Forward/residual normal-volume cancellation for NSR-S

At a live point of a rank-stable NSR-S cell, the frozen projected residual
`B` and the true derivative `F` have the same kernel.  Their normal spaces
therefore agree, but their codomains need not.  This file proves the exact
finite-dimensional coefficient needed by the normal rescaling step:

`normDet (F | N_B ∘ (B | N_B)⁻¹) = J_F / J_B`.

It is deliberately a linear statement.  It neither invokes an a.e. coarea
formula nor turns the result into a nonlinear tube change of variables.
-/

namespace VPSP.P2NSRSForwardResidualNormalCancellation

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram

noncomputable section

/-- Restrict a true forward derivative to the canonical normal space of a
possibly different residual derivative.  The two normal spaces are later
identified by a literal kernel equality, not by a selected frame. -/
def forwardOnResidualNormal
    {E G Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : E →L[ℝ] Y) (B : E →L[ℝ] G) :
    canonicalNormalSpace B →L[ℝ] Y :=
  F.comp (canonicalNormalSpace B).subtypeL

/-- If the true and residual derivatives have the same kernel, restricting
the true derivative to the residual normal space has exactly the intrinsic
forward normal volume. -/
theorem normalGramFactor_forwardOnResidualNormal_eq_forward_of_ker_eq
    {E G Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : E →L[ℝ] Y) (B : E →L[ℝ] G)
    (hker : B.toLinearMap.ker = F.toLinearMap.ker) :
    normalGramFactor (forwardOnResidualNormal F B) =
      normalGramFactor (canonicalNormalRestriction F) := by
  have hnormal : canonicalNormalSpace B = canonicalNormalSpace F := by
    unfold canonicalNormalSpace
    exact congrArg (fun K : Submodule ℝ E => Kᗮ) hker
  let e := LinearIsometryEquiv.ofEq (canonicalNormalSpace B)
    (canonicalNormalSpace F) hnormal
  have hmap : forwardOnResidualNormal F B =
      (canonicalNormalRestriction F).comp e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    change F (u : E) = F ((e u : canonicalNormalSpace F) : E)
    simp [e]
  rw [hmap]
  change ((canonicalNormalRestriction F).toLinearMap.comp e.toLinearMap).normDet =
    (canonicalNormalRestriction F).toLinearMap.normDet
  have hdim : Module.finrank ℝ (canonicalNormalSpace B) =
      Module.finrank ℝ (canonicalNormalSpace F) := e.toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq e.toLinearMap
    (canonicalNormalRestriction F).toLinearMap hdim]
  have he : e.toLinearMap.normDet = 1 := by
    exact e.toLinearIsometry.normDet_eq_one
  rw [he, mul_one]

/-- The inverse of a submersive residual normal restriction has reciprocal
normal volume.  This version is stated directly for the canonical inverse,
so the later cancellation needs no auxiliary right-inverse choice. -/
theorem normDet_residualNormalInverse_eq_inv_normalGram
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap.normDet =
      (normalGramFactor (canonicalNormalRestriction B))⁻¹ := by
  let e := canonicalNormalRestrictionEquiv B hsubmersion
  let a := e.toLinearMap.normDet
  let b := e.symm.toLinearMap.normDet
  have hdim : Module.finrank ℝ G = Module.finrank ℝ (canonicalNormalSpace B) :=
    e.symm.finrank_eq
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    exact LinearMap.ext fun g => e.apply_symm_apply g
  have hprod : 1 = a * b := by
    rw [← LinearMap.normDet_id (𝕜 := ℝ) (U := G)]
    rw [← hcomp]
    exact LinearMap.normDet_comp_of_finrank_eq _ _ hdim
  have ha : a ≠ 0 := by
    change (canonicalNormalRestriction B).toLinearMap.normDet ≠ 0
    exact ne_of_gt (normalGramFactor_pos_of_injective _ e.injective)
  change b = (normalGramFactor (canonicalNormalRestriction B))⁻¹
  change b = a⁻¹
  calc
    b = 1 * b := by ring
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha]
    _ = a⁻¹ * (a * b) := by ring
    _ = a⁻¹ * 1 := by rw [← hprod]
    _ = a⁻¹ := by ring

/-- Exact C4 coefficient: composing the true forward derivative with the
normal inverse of the frozen residual produces the ratio `J_F / J_B`.
This is the pointwise normal cancellation required before any Gaussian
rescaling; it contains no tube, coarea, or posterior assertion. -/
theorem normDet_forward_comp_residualNormalInverse_eq_forward_over_residual
    {E G Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : E →L[ℝ] Y) (B : E →L[ℝ] G)
    (hker : B.toLinearMap.ker = F.toLinearMap.ker)
    (hsubmersion : B.toLinearMap.range = ⊤) :
    ((forwardOnResidualNormal F B).comp
      (canonicalNormalRestrictionEquiv B hsubmersion).symm.toContinuousLinearMap).toLinearMap.normDet =
      normalGramFactor (canonicalNormalRestriction F) *
        (normalGramFactor (canonicalNormalRestriction B))⁻¹ := by
  let N := (canonicalNormalRestrictionEquiv B hsubmersion).symm.toContinuousLinearMap
  have hdim : Module.finrank ℝ G = Module.finrank ℝ (canonicalNormalSpace B) :=
    (canonicalNormalRestrictionEquiv B hsubmersion).symm.finrank_eq
  change ((forwardOnResidualNormal F B).toLinearMap.comp N.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq N.toLinearMap
    (forwardOnResidualNormal F B).toLinearMap hdim]
  rw [show (forwardOnResidualNormal F B).toLinearMap.normDet =
      normalGramFactor (canonicalNormalRestriction F) by
    exact normalGramFactor_forwardOnResidualNormal_eq_forward_of_ker_eq F B hker]
  rw [show N.toLinearMap.normDet =
      (normalGramFactor (canonicalNormalRestriction B))⁻¹ by
    exact normDet_residualNormalInverse_eq_inv_normalGram B hsubmersion]

/-- The C4 coefficient for the concrete Gram-projected normal block used by
the inverse chart.  A caller supplies the chart's residual right inverse
`L`; the theorem proves that projecting it by the explicit `B†(BB†)⁻¹B`
formula and then applying the true derivative has the same exact volume
ratio as the canonical residual normal inverse. -/
theorem normDet_forward_comp_frozenResidualNormalRightInverse_eq_forward_over_residual
    {E G Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F : E →L[ℝ] Y) (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hker : B.toLinearMap.ker = F.toLinearMap.ker)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    ((forwardOnResidualNormal F B).comp
      (VPSP.P2NSRSFrozenGramProjection.frozenResidualNormalRightInverse
        B L hsubmersion)).toLinearMap.normDet =
      normalGramFactor (canonicalNormalRestriction F) *
        (normalGramFactor (canonicalNormalRestriction B))⁻¹ := by
  have hnormal :=
    VPSP.P2NSRSFrozenGramProjection.frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
      B L hsubmersion hright
  change ((forwardOnResidualNormal F B).toLinearMap.comp
    (VPSP.P2NSRSFrozenGramProjection.frozenResidualNormalRightInverse
      B L hsubmersion).toLinearMap).normDet = _
  rw [show (VPSP.P2NSRSFrozenGramProjection.frozenResidualNormalRightInverse
      B L hsubmersion).toLinearMap =
      (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap by
    exact hnormal]
  exact normDet_forward_comp_residualNormalInverse_eq_forward_over_residual
    F B hker hsubmersion

end

end VPSP.P2NSRSForwardResidualNormalCancellation

#print axioms VPSP.P2NSRSForwardResidualNormalCancellation.normalGramFactor_forwardOnResidualNormal_eq_forward_of_ker_eq
#print axioms VPSP.P2NSRSForwardResidualNormalCancellation.normDet_residualNormalInverse_eq_inv_normalGram
#print axioms VPSP.P2NSRSForwardResidualNormalCancellation.normDet_forward_comp_residualNormalInverse_eq_forward_over_residual
#print axioms VPSP.P2NSRSForwardResidualNormalCancellation.normDet_forward_comp_frozenResidualNormalRightInverse_eq_forward_over_residual
